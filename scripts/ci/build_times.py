#!/usr/bin/env python3
"""Summarises the module times of a Lake build of PicoFV64 from its logs.

  build_times.py [--root DIR] [--wall-file FILE] [--require-cold] LOG ...
  build_times.py --self-test

Lake prints one line per module it builds, `✔ [i/N] Built <module> (<time>)`, the time in `ms` up
to 1 s, in seconds with one decimal up to 10 s (`10.0s`), in whole seconds above, and left out when
it is 0 ms (read as 0). Lake cuts whole seconds and rounds the decimal without carrying it (1999 ms
prints `1.0s`, 1050 ms `1.1s`), so a time above 1 s can read up to 999 ms low or 50 ms high. The LOGs are read in order (the CI stages'
logs, say); a module taken from a saved build prints no such line. A line that starts like a Lake
job line and says `Built` but does not parse is an error, and so is a module built twice: either
would make the totals wrong. So are logs whose `Built` lines carry no time at all: Lake's ANSI mode
(a terminal) leaves the times out unless `-v` is given. In ANSI mode, or with `-q`, Lake also lists
only the modules that printed messages, so such a log reads as a partial build, which
`--require-cold` rejects.

The import graph is read from the sources under DIR (`--root`, this repository by default):
`PicoFV64` and every PicoFV module it imports, directly or not, found with the `import` pattern of
`imported_modules.py`. The summary gives

  - the modules of that graph built, against its size (`PicoFV64` and what it imports);
  - the PicoFV modules built that `PicoFV64` does not import, and the modules of other packages;
  - the summed time of the graph's modules;
  - the 10 slowest of them;
  - the longest import chain, where a chain's length is the sum of its modules' own times, so
    modules that build at once do not shorten it; a module not built counts 0. A module's own time
    is its wall time beside whatever builds with it in its stage, so it changes with what shares
    the runner;
  - with `--wall-file`, the wall time of each stage it lists (`<stage> <seconds>` per line) and
    their sum.

Exit status: 0; 1 with `--require-cold` when a module of the graph was not built or a module of
another package was (the measure is of this repository's modules, on the libraries' saved builds);
2 when a log, the wall file or the sources cannot be read: a line that does not parse, a module
built twice, no time at all, an import cycle.
"""
import argparse
import contextlib
import os
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
IMPORT = re.compile(r"^import\s+(PicoFV\.[A-Za-z0-9_.]+)", re.MULTILINE)
ANSI = re.compile(r"\x1b\[[0-9;]*m")
# What makes a line a Lake job line that reports a build; such a line must match BUILT.
JOB = re.compile(r"^\S+ \[\d+/\d+\].* Built ")
BUILT = re.compile(
    r"^[✔⚠ℹ✖] \[\d+/\d+\]( \(Optional\))? Built (?P<name>\S+)"
    r"(?: \((?:(?P<ms>\d+)ms|(?P<sd>\d+)\.(?P<d>\d)s|(?P<s>\d+)s)\))?$"
)


class Error(Exception):
    pass


def import_graph(root: Path) -> dict[str, list[str]]:
    """Maps PicoFV64 and every PicoFV module it imports to the PicoFV modules it imports."""
    graph: dict[str, list[str]] = {}
    queue = ["PicoFV64"]
    while queue:
        module = queue.pop()
        if module in graph:
            continue
        path = root / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            raise Error(f"imported but missing: {path.relative_to(root)}")
        graph[module] = sorted(set(IMPORT.findall(path.read_text(encoding="utf-8"))))
        queue.extend(graph[module])
    return graph


def millis(m: re.Match) -> int:
    if m["ms"] is not None:
        return int(m["ms"])
    if m["s"] is not None:
        return int(m["s"]) * 1000
    if m["sd"] is not None:
        return int(m["sd"]) * 1000 + int(m["d"]) * 100
    return 0


def built_times(logs: list[tuple[str, list[str]]]) -> dict[str, int]:
    """Maps each job a `Built` line reports to its time in ms, in the order the logs give."""
    times: dict[str, int] = {}
    timed = False
    for name, lines in logs:
        for n, raw in enumerate(lines, 1):
            line = ANSI.sub("", raw.rstrip("\r\n"))
            if not JOB.match(line):
                continue
            m = BUILT.match(line)
            if not m:
                raise Error(f"{name}:{n}: a Built line that does not parse: {line!r}")
            if m["name"] in times:
                raise Error(f"{name}:{n}: {m['name']} built twice")
            times[m["name"]] = millis(m)
            timed = timed or m["ms"] is not None or m["s"] is not None or m["sd"] is not None
    if times and not timed:
        raise Error("no Built line carries a time: a log from Lake's ANSI mode?")
    return times


def longest_chain(graph: dict[str, list[str]], times: dict[str, int]) -> tuple[int, list[str]]:
    """The import chain ending at PicoFV64 with the largest sum of own times, first import first.
    Ties go to the chain whose modules sort first, so the answer does not depend on the logs'
    order."""
    best: dict[str, tuple[int, list[str]]] = {}
    open_: set[str] = set()

    def visit(module: str) -> tuple[int, list[str]]:
        if module in open_:
            raise Error(f"an import cycle through {module}")
        if module not in best:
            open_.add(module)
            below = (0, [])
            for dep in graph[module]:
                cand = visit(dep)
                if cand[0] > below[0] or (cand[0] == below[0] and cand[1] < below[1]):
                    below = cand
            best[module] = (below[0] + times.get(module, 0), below[1] + [module])
            open_.discard(module)
        return best[module]

    sys.setrecursionlimit(max(1000, 4 * len(graph)))
    return visit("PicoFV64")


def read_walls(path: Path) -> list[tuple[str, float]]:
    walls = []
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        parts = line.split()
        try:
            if len(parts) != 2:
                raise ValueError
            walls.append((parts[0], float(parts[1])))
        except ValueError:
            raise Error(f"{path}:{n}: expected `<stage> <seconds>`: {line!r}") from None
    return walls


def analyse(root: Path, logs: list[tuple[str, list[str]]], walls=None) -> dict:
    graph = import_graph(root)
    times = built_times(logs)
    mod = {m: t for m, t in times.items() if m in graph}
    outside = {m: t for m, t in times.items() if m not in graph and m.split(".")[0] in ("PicoFV", "PicoFV64")}
    other = {m: t for m, t in times.items() if m not in graph and m not in outside}
    chain_ms, chain = longest_chain(graph, times)
    return {
        "graph": len(graph),
        "built": len(mod),
        "missing": sorted(set(graph) - set(mod)),
        "outside": outside,
        "other": other,
        "sum_ms": sum(mod.values()),
        "slowest": sorted(mod.items(), key=lambda kv: (-kv[1], kv[0]))[:10],
        "chain_ms": chain_ms,
        "chain": [(m, times.get(m)) for m in chain],
        "walls": walls,
    }


def fmt(ms) -> str:
    if ms is None:
        return "not built"
    return f"{ms / 1000:.1f} s ({ms / 60000:.1f} min)"


def render(r: dict) -> str:
    out = ["## Build times", ""]
    out.append(f"- modules built: {r['built']} of {r['graph']} (`PicoFV64` and the PicoFV modules it imports)")
    if r["missing"]:
        shown = ", ".join(f"`{m}`" for m in r["missing"][:5])
        out.append(f"- not built: {len(r['missing'])} ({shown}{', …' if len(r['missing']) > 5 else ''})")
    out.append(f"- PicoFV modules built that `PicoFV64` does not import: {len(r['outside'])}, "
               f"{fmt(sum(r['outside'].values()))}")
    out.append(f"- modules of other packages built: {len(r['other'])}, {fmt(sum(r['other'].values()))}")
    out.append(f"- summed module time: {fmt(r['sum_ms'])}")
    out.append(f"- longest import chain: {fmt(r['chain_ms'])}, {len(r['chain'])} modules")
    if r["walls"] == []:
        out.append("- wall time: no stage finished")
    elif r["walls"] is not None:
        total = sum(s for _, s in r["walls"])
        out.append(f"- wall time: {total:.0f} s ({total / 60:.1f} min)")
        out += ["", "| stage | wall |", "|---|---|"]
        out += [f"| {name} | {s:.0f} s ({s / 60:.1f} min) |" for name, s in r["walls"]]
    out += ["", "### Slowest modules", "", "| module | time |", "|---|---|"]
    out += [f"| `{m}` | {fmt(t)} |" for m, t in r["slowest"]]
    out += ["", "### Longest import chain, first import first", "", "| module | time |", "|---|---|"]
    out += [f"| `{m}` | {fmt(t)} |" for m, t in r["chain"]]
    return "\n".join(out) + "\n"


def self_test() -> int:
    """Plants a graph whose longest chain by time is not the longest by steps, a log with each time
    format Lake prints (`10.0s` and no time among them), a module outside the graph and one of
    another package, and checks the summary; then
    checks that a bad line, a module built twice and a warm build are caught."""
    sources = {
        "PicoFV64.lean": "import PicoFV.A\nimport PicoFV.D\nimport Mathlib.Foo\n",
        "PicoFV/A.lean": "import PicoFV.B\n",
        "PicoFV/B.lean": "import PicoFV.C\n-- import PicoFV.D is not an import\n",
        "PicoFV/C.lean": "",
        "PicoFV/D.lean": "",
        "PicoFV/E.lean": "import PicoFV.C\n",
        "cycle/PicoFV64.lean": "import PicoFV.A\n",
        "cycle/PicoFV/A.lean": "import PicoFV.B\n",
        "cycle/PicoFV/B.lean": "/-!\nimport PicoFV.A\n-/\n",
    }
    log = [
        "info: some line Lake prints",
        "✔ [1/9] Built PicoFV.C",
        "⚠ [2/9] Built PicoFV.B (10.0s)",
        "warning: a line Lean prints, with Built in it",
        "✔ [3/9] Built PicoFV.A (1.2s)",
        "\x1b[32m✔ [4/9] Built PicoFV.D (40s)\x1b[0m",
        "✔ [5/9] Built PicoFV.E (700ms)",
        "✔ [6/9] Built Mathlib.Foo (5s)",
        "✔ [7/9] Built PicoFV64 (1.0s)",
    ]
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for path, text in sources.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text, encoding="utf-8")
        walls = [("one", 60.0), ("two", 30.5)]
        r = analyse(root, [("a.log", log[:4]), ("b.log", log[4:])], walls)
        want = {
            "graph": 5, "built": 5, "missing": [], "outside": {"PicoFV.E": 700},
            "other": {"Mathlib.Foo": 5000}, "sum_ms": 52200, "chain_ms": 41000,
            "chain": [("PicoFV.D", 40000), ("PicoFV64", 1000)],
        }
        for key, value in want.items():
            if r[key] != value:
                failures.append(f"{key}: {r[key]!r}, want {value!r}")
        if [m for m, _ in r["slowest"]] != ["PicoFV.D", "PicoFV.B", "PicoFV.A", "PicoFV64", "PicoFV.C"]:
            failures.append(f"slowest: {r['slowest']!r}")
        text = render(r)
        for line in ("modules built: 5 of 5", "summed module time: 52.2 s", "longest import chain: 41.0 s",
                     "wall time: 90 s (1.5 min)"):
            if line not in text:
                failures.append(f"summary lacks {line!r}")
        for case, lines in {
            "a bad line": log + ["✔ [8/9] Built PicoFV.F (12 s)"],
            "a module built twice": log + ["✔ [8/9] Built PicoFV.C (300ms)"],
        }.items():
            try:
                analyse(root, [("c.log", lines)])
                failures.append(f"{case} passed")
            except Error:
                pass
        try:
            analyse(root, [("e.log", ["✔ [1/2] Built PicoFV.C", "✔ [2/2] Built PicoFV64"])])
            failures.append("a log with no time passed")
        except Error:
            pass
        try:
            analyse(root / "cycle", [("f.log", log)])
            failures.append("an import cycle passed")
        except Error:
            pass
        warm_log = [line for line in log if "PicoFV.B" not in line]
        warm = analyse(root, [("d.log", warm_log)])
        if warm["missing"] != ["PicoFV.B"] or warm["built"] != 4:
            failures.append(f"warm build: {warm['built']} built, missing {warm['missing']!r}")
        # --require-cold: 1 on a warm build or a library rebuilt, 0 on a cold build without one.
        for case, lines, want_status in (
            ("a warm build", [line for line in warm_log if "Mathlib" not in line], 1),
            ("a library rebuilt", log, 1),
            ("a cold build", [line for line in log if "Mathlib" not in line], 0),
        ):
            (root / "g.log").write_text("\n".join(lines) + "\n", encoding="utf-8")
            with open(os.devnull, "w") as null, contextlib.redirect_stdout(null), contextlib.redirect_stderr(null):
                got = main(["--root", str(root), "--require-cold", str(root / "g.log")])
            if got != want_status:
                failures.append(f"--require-cold on {case}: exit {got}, want {want_status}")
    print("self-test:", "OK" if not failures else "FAILED\n  " + "\n  ".join(failures))
    return 0 if not failures else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("logs", nargs="*", type=Path, metavar="LOG")
    ap.add_argument("--root", type=Path, default=ROOT, help="the repository whose sources give the graph")
    ap.add_argument("--wall-file", type=Path, help="lines of `<stage> <seconds>`")
    ap.add_argument("--require-cold", action="store_true",
                    help="exit 1 unless every module of the graph built and no other package's did")
    ap.add_argument("--self-test", action="store_true", help="check the script on a planted build")
    a = ap.parse_args(argv)
    if a.self_test:
        try:
            return self_test()
        except (Error, RecursionError) as e:  # the planted build itself did not read
            print(f"self-test: FAILED\n  {e}")
            return 1
    if not a.logs:
        ap.error("no LOG given")
    try:
        logs = [(str(p), p.read_text(encoding="utf-8", errors="replace").splitlines()) for p in a.logs]
        walls = read_walls(a.wall_file) if a.wall_file else None
        r = analyse(a.root, logs, walls)
    except (Error, OSError, ValueError, RecursionError) as e:
        print(f"build_times: {e}", file=sys.stderr)
        return 2
    sys.stdout.write(render(r))
    status = 0
    if a.require_cold and r["missing"]:
        print(f"build_times: {len(r['missing'])} of {r['graph']} modules not built: a stage failed or "
              "stopped, or the build was not cold", file=sys.stderr)
        status = 1
    if a.require_cold and r["other"]:
        print(f"build_times: {len(r['other'])} modules of other packages built: a library was rebuilt",
              file=sys.stderr)
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
