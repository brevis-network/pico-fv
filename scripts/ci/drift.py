#!/usr/bin/env python3
"""Lists where Pico branches differ from the Pico pinned in extractor/Cargo.toml.

    scripts/ci/drift.py [--repo URL] [--work DIR] [BRANCH ...]     (default branches: dev main)
    scripts/ci/drift.py --pico DIR [--strict] [--work DIR]

With `--pico`, it compares the commit checked out in DIR (a clone of Pico holding the
pinned tag or commit) instead of Pico's branches, against the extraction files committed here,
which CI keeps equal to the pin's except those listed in extractor/pending.txt: one extractor build
instead of two. A pending file is reported, not counted as a change. The chip lists are counted, not
compared with the pin's, so a chip Pico adds is not flagged there; the weekly branch report
shows it. Pico's `FV` workflow is meant to run it this way.

For each branch it reports:

- per extracted chip and gadget, whether the branch's constraints are the same as the pin's or
  differ: the pinned extractor writes the pin's extraction (`--all`), and a copy of extractor/
  re-pointed at the branch's commit compares its own extraction with it (`--compare`), ignoring
  the first line, which names the commit;
- Pico's two RISC-V chip lists (`RiscvChipType::all_chip_variants`, `mle_riscv_air_refs`) against
  the pin's, and whether each extracted chip is still in them (`--lists`);
- the Plonky3 revisions Pico's Cargo.toml names, against the extractor's, and Pico's Rust toolchain
  against the extractor's (the copy builds with the extractor's);
- the files under vm/src/machine/builder/ changed since the pin.

The pin is not changed: the copy lives in the work directory. It builds into extractor/target,
so only Pico's crates compile again; the next `cargo run` in extractor/ relinks the pinned binary.
The report is printed, and appended to $GITHUB_STEP_SUMMARY when set.

With `--strict` (only with `--pico`), it also exits 1 when an extracted chip's constraints differ,
a file is added or removed, or an extracted chip is missing from Pico's chip lists: a change the
proofs do not cover.

Exits 1 when a branch could not be compared: Pico could not be cloned, the branch was not found,
the copy did not build, a comparison or list came out empty, or any other error. A run that
compared nothing does not pass.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import traceback
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXTRACTOR = ROOT / "extractor"
DEFAULT_REPO = "https://github.com/brevis-network/pico.git"
PICO_DEP = re.compile(r'^(pico-vm|pico-mle-core) = \{ git = "([^"]+)", (?:tag|rev) = "([^"]+)" \}$', re.M)
# A line that is not a comment naming a Plonky3 revision.
P3_REV = re.compile(r'^[^#\n]*Plonky3\.git", rev = "([^"]+)"', re.M)
CHANNEL = re.compile(r'^channel = "([^"]+)"', re.M)


class NotCompared(Exception):
    """A branch that could not be compared; the message says why."""


def run(cmd, cwd=None, env=None, check=True):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if check and proc.returncode != 0:
        raise NotCompared(f"`{' '.join(map(str, cmd))}` failed:\n{tail(proc.stderr)}")
    return proc


def tail(text, lines=15):
    return "\n".join(text.strip().splitlines()[-lines:])


def read_pin():
    manifest = (EXTRACTOR / "Cargo.toml").read_text()
    deps = PICO_DEP.findall(manifest)
    refs = {ref for _, _, ref in deps}
    p3 = set(P3_REV.findall(manifest))
    if len(deps) != 2 or len(refs) != 1 or len(p3) != 1:
        sys.exit(f"cannot read the pin from {EXTRACTOR / 'Cargo.toml'}")
    channel = CHANNEL.findall((EXTRACTOR / "rust-toolchain.toml").read_text())
    if len(channel) != 1:
        sys.exit(f"cannot read the toolchain from {EXTRACTOR / 'rust-toolchain.toml'}")
    return refs.pop(), p3.pop(), channel[0]


def parse_lists(text):
    """`--lists` output: `chiptype <name>`, `air <name>`, and `extracted` lines whose three
    fields are tab-separated, since AIR names can contain spaces."""
    lists = {"chiptype": [], "air": [], "extracted": []}
    for line in text.splitlines():
        kind, _, rest = line.partition(" ")
        if kind not in lists:
            raise NotCompared(f"unexpected `--lists` line: {line}")
        if kind == "extracted":
            rest = rest.split("\t")
            if len(rest) != 3:
                raise NotCompared(f"unexpected `--lists` line: {line}")
        lists[kind].append(rest)
    return lists


def extractor_at_pin(work):
    """The pin's extraction directory and chip lists, from the extractor as committed."""
    pin_dir = work / "pin"
    shutil.rmtree(pin_dir, ignore_errors=True)
    cargo = ["cargo", "run", "--release", "--locked", "--quiet", "--"]
    try:
        run([*cargo, "--all", pin_dir], cwd=EXTRACTOR)
        lists = parse_lists(run([*cargo, "--lists"], cwd=EXTRACTOR).stdout)
    except NotCompared as e:
        publish(f"# Pico drift: not compared\n\nThe extractor at the pin failed:\n\n```\n{e}\n```\n")
        sys.exit(1)
    return pin_dir, lists


def publish(text):
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write(text)


def extractor_at(branch, commit, source, p3_rev, work, pin_p3):
    """Builds a copy of extractor/ against `commit` of `source` (a git URL, or a Path to a local
    checkout) and returns its binary."""
    copy = work / f"extractor-{branch.replace('/', '-')}"
    shutil.rmtree(copy, ignore_errors=True)
    shutil.copytree(EXTRACTOR, copy, ignore=shutil.ignore_patterns("target", "target-*"))
    manifest = copy / "Cargo.toml"
    if isinstance(source, Path):
        crate = {"pico-vm": "vm", "pico-mle-core": "mle-core"}
        dep = lambda m: f'{m[1]} = {{ path = "{source / crate[m[1]]}" }}'
    else:
        dep = lambda m: f'{m[1]} = {{ git = "{source}", rev = "{commit}" }}'
    text = PICO_DEP.sub(dep, manifest.read_text())
    # The extractor's Plonky3 crates must be the ones Pico builds with, or the AIR types differ.
    text = text.replace(f'rev = "{pin_p3}"', f'rev = "{p3_rev}"')
    manifest.write_text(text)
    env = {**os.environ, "CARGO_TARGET_DIR": str(EXTRACTOR / "target")}
    run(["cargo", "update", "--quiet", "-p", "pico-vm", "-p", "pico-mle-core"], cwd=copy, env=env)
    build = run(["cargo", "build", "--release", "--quiet"], cwd=copy, env=env, check=False)
    if build.returncode != 0:
        raise NotCompared(f"the extractor does not build against {branch} ({commit[:8]}):\n"
                          f"{tail(build.stderr)}")
    return EXTRACTOR / "target" / "release" / "pico-fv-extractor"


def list_changes(name, pin, now):
    # Counted, not tested for membership: some AIR names occur twice in the list.
    added = list((Counter(now) - Counter(pin)).elements())
    removed = list((Counter(pin) - Counter(now)).elements())
    lines = [f"- `{name}`: {len(now)} entries ({len(pin)} at the pin)"]
    lines += [f"  - added: `{x}`" for x in added]
    lines += [f"  - removed: `{x}`" for x in removed]
    if not added and not removed and pin != now:
        lines.append("  - same entries, order changed")
    return lines


def compare_branch(out, branch, repo, clone, work, pin, pin_dir, pin_lists):
    """Appends the branch's report to `out`; raises NotCompared when it cannot compare."""
    found = run(["git", "rev-parse", "--verify", "--quiet", f"origin/{branch}^{{commit}}"],
                cwd=clone, check=False)
    if found.returncode != 0:
        raise NotCompared(f"branch `{branch}` not found in {repo}")
    return compare_commit(out, branch, found.stdout.strip(), clone, repo, work, pin, pin_dir,
                          pin_lists)


def compare_commit(out, branch, commit, clone, source, work, pin, pin_dir, pin_lists):
    """Appends the report for `commit` (in the git directory `clone`) to `out` and returns the
    differences the proofs do not cover; raises NotCompared when it cannot compare. Without
    `pin_lists` the chip lists are counted, not compared with the pin's."""
    pin_ref, pin_p3, pin_channel = pin
    out += [f"## `{branch}` at `{commit[:8]}`", ""]

    pico_manifest = run(["git", "show", f"{commit}:Cargo.toml"], cwd=clone).stdout
    p3_revs = sorted(set(P3_REV.findall(pico_manifest)))
    if not p3_revs:
        raise NotCompared(f"no Plonky3 revision in Pico's Cargo.toml at {branch}")
    same = len(p3_revs) == 1 and (p3_revs[0].startswith(pin_p3) or pin_p3.startswith(p3_revs[0]))
    state = "same" if same else "differs"
    out += [f"**Plonky3**: {state}: Pico names {', '.join(f'`{r}`' for r in p3_revs)}, "
            f"the extractor `{pin_p3}`", ""]
    if len(p3_revs) != 1:
        raise NotCompared("Pico names more than one Plonky3 revision")

    toolchain = run(["git", "show", f"{commit}:rust-toolchain"], cwd=clone, check=False).stdout
    channel = CHANNEL.findall(toolchain)
    channel = channel[0] if len(channel) == 1 else "unknown"
    out += [f"**Rust toolchain**: {'same' if channel == pin_channel else 'differs'}: Pico "
            f"`{channel}`, the extractor `{pin_channel}` (the copy builds with the extractor's)", ""]

    builder = run(["git", "diff", "--no-renames", "--name-status", pin_ref, commit, "--",
                   "vm/src/machine/builder/"], cwd=clone).stdout.split("\n")
    builder = [line.replace("\t", " ") for line in builder if line]
    out.append(f"**`vm/src/machine/builder/` since `{pin_ref}`**: "
               + (f"{len(builder)} files" if builder else "no change"))
    out += [f"- `{line}`" for line in builder]
    out.append("")

    binary = extractor_at(branch, commit, source, p3_revs[0], work, pin_p3)
    rows = run([binary, "--compare", pin_dir]).stdout.split("\n")
    rows = [row.split(" ", 1) for row in rows if row]
    if any(len(row) != 2 for row in rows):
        raise NotCompared("unexpected `--compare` output")
    compared = [name for status, name in rows if status in ("same", "differs")]
    if not compared:
        raise NotCompared("the comparison listed no chip")
    counts = {s: sum(1 for status, _ in rows if status == s)
              for s in ("same", "differs", "added", "removed")}
    out.append("**Constraints**: " + ", ".join(f"{n} {s}" for s, n in counts.items() if n))
    for status in counts:
        names = [name for s, name in rows if s == status]
        if names:
            out.append(f"- {status}: " + ", ".join(f"`{name}`" for name in names))
    out.append("")

    lists = parse_lists(run([binary, "--lists"]).stdout)
    if not all(lists.values()):
        empty = [k for k, v in lists.items() if not v]
        raise NotCompared(f"empty chip list: {', '.join(empty)}")
    out.append("**Chip lists**")
    if pin_lists:
        out += list_changes("RiscvChipType::all_chip_variants", pin_lists["chiptype"],
                            lists["chiptype"])
        out += list_changes("mle_riscv_air_refs", pin_lists["air"], lists["air"])
    else:
        out.append(f"- `RiscvChipType::all_chip_variants`: {len(lists['chiptype'])} entries")
        out.append(f"- `mle_riscv_air_refs`: {len(lists['air'])} entries")
    missing = []
    for lean_name, chip_name, air_name in lists["extracted"]:
        if chip_name not in lists["chiptype"]:
            missing.append(f"  - `{lean_name}` (`{chip_name}`) is not in `all_chip_variants`")
        if air_name not in lists["air"]:
            missing.append(f"  - `{lean_name}` (`{air_name}`) is not in `mle_riscv_air_refs`")
    out.append(f"- extracted chips: {len(lists['extracted'])}, "
               + ("all in both lists" if not missing else "some missing"))
    out += missing
    out.append("")
    return [f"{s} {name}" for s, name in rows if s != "same"] + missing


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("branches", nargs="*", help="Pico branches (default: dev main)")
    parser.add_argument("--repo", default=DEFAULT_REPO, help="Pico's git URL (default: %(default)s)")
    parser.add_argument("--work", type=Path, help="work directory, kept (default: a temporary one)")
    parser.add_argument("--pico", type=Path, help="compare this local Pico checkout's commit instead")
    parser.add_argument("--strict", action="store_true",
                        help="also exit 1 when a change is found that the proofs do not cover")
    args = parser.parse_args()
    if args.strict and not args.pico:
        parser.error("--strict needs --pico")
    if args.pico and (args.branches or args.repo != DEFAULT_REPO):
        parser.error("--pico compares one local checkout: give no branch and no --repo")
    args.branches = args.branches or ["dev", "main"]

    pin = read_pin()
    pin_ref = pin[0]
    # Absolute: the pinned extractor runs from extractor/, the copies' binaries from here.
    work = (args.work or Path(tempfile.mkdtemp(prefix="pico-drift-"))).resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.pico:
        status = compare_local(args.pico.resolve(), work, pin, args.strict)
        if not args.work:
            shutil.rmtree(work, ignore_errors=True)
        return status

    report = [f"# Pico drift from the pin `{pin_ref}`", "",
              f"Compared against `{args.repo}`. The constraints are compared without the "
              "first line of each file, which names the commit.", ""]
    pin_dir, pin_lists = extractor_at_pin(work)

    clone = work / "pico"
    try:
        # A clone left by an earlier run with another --repo is not reused.
        if clone.exists() and run(["git", "remote", "get-url", "origin"], cwd=clone,
                                  check=False).stdout.strip() != args.repo:
            shutil.rmtree(clone)
        if not clone.exists():
            run(["git", "clone", "--quiet", "--filter=blob:none", "--no-checkout", args.repo,
                 clone])
        run(["git", "fetch", "--quiet", "--tags", "origin"], cwd=clone)
        cloned = None
    except NotCompared as e:
        cloned = str(e)

    failed = []
    for branch in args.branches:
        out = []
        try:
            if cloned:
                raise NotCompared(cloned)
            compare_branch(out, branch, args.repo, clone, work, pin, pin_dir, pin_lists)
        except Exception as e:  # every failure is reported, and the run still publishes
            failed.append(branch)
            reason = str(e) if isinstance(e, NotCompared) else tail(traceback.format_exc())
            out = out or [f"## `{branch}`", ""]
            out += ["**Not compared**:", "", "```", reason, "```", ""]
        report += out
    if failed:
        report.append(f"Not compared: {', '.join(failed)}.")
    publish("\n".join(report) + "\n")
    if failed and os.environ.get("GITHUB_ACTIONS"):
        print(f"::error::not compared: {', '.join(failed)} (see the job summary)")
    if not args.work:
        shutil.rmtree(work, ignore_errors=True)
    return 1 if failed else 0


def compare_local(pico, work, pin, strict):
    """`--pico`: the checked-out commit of `pico` against the committed extraction files."""
    out = [f"# Pico against the proofs' extraction (pin `{pin[0]}`)", "",
           f"Compared the commit checked out in `{pico}` with `PicoFV/RV64IM/Extraction/`, "
           "without the first line of each file, which names the commit.", ""]
    try:
        commit = run(["git", "rev-parse", "HEAD"], cwd=pico).stdout.strip()
        changes = compare_commit(out, "HEAD", commit, pico, pico, work, pin,
                                 ROOT / "PicoFV" / "RV64IM" / "Extraction", None)
        # A pending file holds an older extraction on purpose, so it differs from any Pico.
        pending = {line.strip().removesuffix(".lean")
                   for line in (EXTRACTOR / "pending.txt").read_text().splitlines()
                   if line.strip() and not line.startswith("#")}
        held = [c for c in changes if c.split(" ", 1)[-1] in pending]
        changes = [c for c in changes if c not in held]
        if held:
            out += ["**Pending** (extractor/pending.txt; not counted): "
                    + ", ".join(f"`{c}`" for c in held), ""]
    except Exception as e:  # reported like a branch that could not be compared
        reason = str(e) if isinstance(e, NotCompared) else tail(traceback.format_exc())
        publish("\n".join(out + ["**Not compared**:", "", "```", reason, "```", ""]) + "\n")
        if os.environ.get("GITHUB_ACTIONS"):
            print("::error::not compared (see the job summary)")
        return 1
    if changes:
        out += ["**Not covered by the proofs**: the chips above that differ, were added or removed, "
                "or left a chip list. The proofs in pico-fv must be repaired before they hold for "
                "this commit.", ""]
    publish("\n".join(out) + "\n")
    if changes and strict:
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::error::{len(changes)} finding(s) the proofs do not cover (see the job summary)")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
