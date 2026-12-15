#!/usr/bin/env python3
"""Builds the statement explorer: site/dist/index.html and site/dist/data/*.js, opened from disk.

  python3 site/build.py                 export, check, write dist/
  python3 site/build.py --no-export     reuse site/export.json when it was read from this tree
  python3 site/build.py --check         export and check only; exit 1 on stale or unreviewed English
  python3 site/build.py --stamp NAME…   record that the English of NAME was read against its Lean

The build stops, and writes nothing, when the page would differ from what the repository checks:
a statement that is not its line in signatures.txt, a definition set that is not definitions.txt,
a theorem list that is not theorems.d, a constraint count that is not its file's own count, or a
link to something the data does not hold. It never writes English; site/spec/ is hand-written.
"""
import base64, fnmatch, hashlib, json, os, pathlib, re, subprocess, sys, tomllib

SITE = pathlib.Path(__file__).resolve().parent
ROOT = SITE.parent
CHECK = ROOT / "scripts/fv-check"
SPEC = SITE / "spec"
DIST = SITE / "dist"
EXPORT = SITE / "export.json"
STATE = SITE / "export.state.json"
STAMPS = SPEC / "stamps.json"
PAGE_LIMIT = 3 * 1024 * 1024
FONTS = {"300": "poppins-light", "400": "poppins-regular", "500": "poppins-medium"}  # site/fonts/, OFL

sys.dont_write_bytecode = True  # leave no cache in scripts/
sys.path.insert(0, str(CHECK))
import soundness_facts  # noqa: E402  (read, never edited: pin, axiom classes, instruction lists)


def sh(*args, **kw):
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, text=True, **kw).stdout


def stop(msg):
    sys.exit(f"build.py: {msg}")


def digest(*parts):
    return hashlib.sha256("\x00".join(parts).encode()).hexdigest()[:16]


# ---------------------------------------------------------------------------------------------
# The compiled build and its export

def tree_state():
    """The commit checked out, whether tracked files outside site/ differ from it, and the
    exporter's own text: an export read from another state is not reused."""
    dirty = sh("git", "status", "--porcelain", "--untracked-files=no", "--", ".", ":!site").strip()
    return {"sha": sh("git", "rev-parse", "HEAD").strip(), "dirty": bool(dirty),
            "exporter": digest((SITE / "Export.lean").read_text())}


def export(reuse):
    if reuse:
        was = json.loads(STATE.read_text()) if STATE.exists() else None
        if was == tree_state() and not was["dirty"] and EXPORT.exists():
            return json.loads(EXPORT.read_text())
        print("site/export.json was read from another tree, or tracked files outside site/ have changed; exporting again")
    r = subprocess.run(["lake", "build", "PicoFV64", "--no-build"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        stop("the compiled build is behind the source; run `lake build PicoFV64` first.\n"
             + (r.stdout + r.stderr)[-600:])
    env = dict(os.environ, PICOFV_EXPORT_OUT=str(EXPORT))
    env.pop("PICOFV_EXPORT_NAMES", None)
    print(sh("lake", "env", "lean", "site/Export.lean", env=env).strip())
    STATE.write_text(json.dumps(tree_state()))
    return json.loads(EXPORT.read_text())


# ---------------------------------------------------------------------------------------------
# Repository facts, read as the checker reads them

def theorem_lists():
    """[(group, name)] in the order Report.lean reads theorems.d."""
    out = []
    for path in sorted((CHECK / "theorems.d").glob("*.txt"), key=lambda p: str(p)):
        out += [(path.stem, l.strip()) for l in path.read_text().splitlines() if l.strip()]
    return out


def name_lines(path):
    out = {}
    for line in path.read_text().splitlines():
        if line.strip():
            name, _, rest = line.partition(" ")
            out[name] = rest
    return out


def axiom_class(axs, spec):
    """The classes of soundness_facts.axioms(), in its order."""
    core, comp = soundness_facts.CORE, soundness_facts.COMPILER
    return ("kernel only" if axs <= core else
            "kernel + compiler" if axs <= core | comp else
            "kernel + compiler + RISC-V spec axioms" if axs <= core | comp | spec else
            "other")


def pin():
    text = soundness_facts.pin()
    m = re.match(r"Pico (\S+), commit \[`([0-9a-f]+)`\]\(https://github.com/brevis-network/pico/commit/([0-9a-f]{40})\)", text)
    if not m:
        stop(f"soundness_facts.pin() changed its form: {text}")
    return {"tag": m[1], "rev": m[3]}


def constraint_counts():
    """{extraction module: count}; each file's own `--Num constraints` must equal its definitions."""
    out = {}
    for path in sorted((ROOT / "PicoFV/RV64IM/Extraction").glob("*.lean")):
        text = path.read_text()
        m = re.search(r"^--Num constraints: (\d+)$", text, re.M)
        if not m:
            continue
        n = len(re.findall(r"^@\[extracted_constraint_definition\] def constraint_\d+ ", text, re.M))
        if n != int(m[1]):
            stop(f"{path.relative_to(ROOT)} says --Num constraints: {m[1]} but defines {n}")
        out["PicoFV.RV64IM.Extraction." + path.stem] = n
    return out


def notations():
    """{word: [meaning, path:line]} for each `notation "word" => meaning` of this repository: the
    source as written shows such words, which no .ilean entry links."""
    out = {}
    for path in sorted((ROOT / "PicoFV").rglob("*.lean")):
        for i, line in enumerate(path.read_text().split("\n"), 1):
            m = re.match(r'\s*(?:local\s+)?notation\s+"(\w+)"\s*=>\s*(.+?)\s*$', line)
            if m:
                out[m[1]] = [m[2], f"{path.relative_to(ROOT)}:{i}"]
    return out


def soundness_sections():
    """{code: GitHub anchor} for the lettered sections of SOUNDNESS.md (`### A3. Hypotheses ...`), so
    the page can link an assumption kind or an axiom class to the section that discusses it."""
    out = {}
    for line in (ROOT / "SOUNDNESS.md").read_text().split("\n"):
        m = re.match(r"###\s+([A-Z]\d+)\.\s+(.+?)\s*$", line)
        if m:
            slug = re.sub(r"[^\w\- ]", "", f"{m[1]}. {m[2]}".lower()).replace(" ", "-")
            out[m[1]] = slug
    return out


def packages():
    """{root module name: (repository URL, rev, directory)} for linking dependency source."""
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[1]
    out = {r: ("https://github.com/leanprover/lean4", toolchain, None) for r in ("Init", "Lean", "Std", "Lake")}
    for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        d = ROOT / ".lake/packages" / p["name"]
        if d.is_dir():
            for f in d.iterdir():
                if f.suffix == ".lean" and (d / f.stem).is_dir():
                    out.setdefault(f.stem, (p["url"].removesuffix(".git"), p["rev"], ""))
    return out


# ---------------------------------------------------------------------------------------------
# Source text and the .ilean join

def utf16_to_index(line, col16):
    """.ilean columns count UTF-16 units (LSP positions); Python indexes code points."""
    units = 0
    for i, ch in enumerate(line):
        if units >= col16:
            return i
        units += 2 if ord(ch) > 0xFFFF else 1
    return len(line)


OPEN, CLOSE = "([{⟨", ")]}⟩"
WORD = re.compile(r"[A-Za-z_][\w']*")


def statement_end(text):
    """Where a declaration's statement ends: its `:=` at bracket depth 0, a `:=` that belongs to
    a `let` or `have` inside the statement skipped. -1 when there is none."""
    depth, pending, i, n = 0, {}, 0, len(text)
    while i < n:
        if text.startswith("--", i):
            i = text.find("\n", i) % (n + 1) if "\n" in text[i:] else n
            continue
        if text.startswith("/-", i):
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            continue
        c = text[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            pending.pop(depth, None)
            depth = max(0, depth - 1)
        elif text.startswith(":=", i):
            if pending.get(depth, 0) > 0:
                pending[depth] -= 1
            elif depth == 0:
                return i
            i += 2
            continue
        else:
            w = WORD.match(text, i)
            if w and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'")):
                if w[0] in ("let", "have"):
                    pending[depth] = pending.get(depth, 0) + 1
                i = w.end()
                continue
        i += 1
    return -1


class Sources:
    def __init__(self):
        self.files, self.ileans = {}, {}
        self.unlinked = set()

    def lines(self, module):
        if module not in self.files:
            self.files[module] = (ROOT / (module.replace(".", "/") + ".lean")).read_text().split("\n")
        return self.files[module]

    def usages(self, module):
        """{line (1-based): {(start, end): {name}}} in code points."""
        if module not in self.ileans:
            il = json.loads((ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".ilean")).read_text())
            lines, out = self.lines(module), {}
            for key, v in il["references"].items():
                k = json.loads(key)
                if "c" not in k:
                    continue
                for u in v["usages"]:
                    if u[0] != u[2]:
                        continue
                    text = lines[u[0]]
                    span = (utf16_to_index(text, u[1]), utf16_to_index(text, u[3]))
                    out.setdefault(u[0] + 1, {}).setdefault(span, set()).add(k["c"]["n"])
            self.ileans[module] = out
        return self.ileans[module]

    def slice(self, module, rng, name, resolve, statement_only=False):
        """The declaration's source from its range, as [first line, text, links], links being
        [offset, length, target] for each identifier the compiler resolved to one constant the
        data holds. A theorem's slice ends before its proof. None when the range does not hold
        the declaration's own name: a command that generates declarations (`define_air`) gives
        them a range of its choosing, which is not their source."""
        (l0, c0), (l1, c1) = rng
        lines = self.lines(module)
        if l0 == l1:
            text = lines[l0 - 1][c0:c1]
        else:
            text = "\n".join([lines[l0 - 1][c0:]] + lines[l0:l1 - 1] + [lines[l1 - 1][:c1]])
        parts = str(name).split(".")
        # the name as declared may carry part of its namespace (`def ALUBus.Spec`); an anonymous
        # instance (`instance : C x`) is named by Lean, so its name is not in its text
        named = any(re.search(r"(?<![\w.'])" + re.escape(".".join(parts[i:])) + r"(?![\w'])", text)
                    for i in range(len(parts)))
        anon = parts[-1].startswith("inst") and re.match(
            r"(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|scoped)\s+)*instance\s*[:\[{(]", text)
        if not named and not anon:
            return None
        if statement_only:
            cut = statement_end(text)
            if cut < 0:
                stop(f"no `:=` closes the statement at {module}:{l0}")
            text = text[:cut].rstrip()
        # start at column 0 so later lines keep their indentation relative to the first, then
        # drop the indentation every line shares
        rows = text.split("\n")
        rows[0] = " " * c0 + rows[0]
        cut = min((len(r) - len(r.lstrip(" ")) for r in rows if r.strip()), default=0)
        links, offset = [], 0
        uses = self.usages(module)
        for i, line in enumerate(rows):
            ln = l0 + i
            for (s, e), cands in sorted(uses.get(ln, {}).items()):
                if s < max(cut, c0 if i == 0 else 0) or e > len(line):
                    continue
                targets = {resolve(c) for c in cands}
                if len(targets) != 1 or None in targets:
                    self.unlinked |= {(module, ln, s)}
                    continue
                links.append([offset + s - cut, e - s, targets.pop()])
            offset += len(line[cut:]) + 1
        text = "\n".join(r[cut:] for r in rows)
        return [l0, text, links]


    AIR = re.compile(r'^#define_(?:sub)?air "(\w+)"')

    def generator(self, module, name):
        """For a declaration `define_air` or `define_subair` generated: the command's text, as
        [first line, text, links, marked line], the marked line being the one that names the
        column or sub-air in quotes (none for the structure itself). None when no command in the
        module names its structure."""
        parts = str(name).split(".")
        struct = parts[-2] if len(parts) > 1 else parts[-1]
        struct = re.sub(r"^(Valid_|Raw_)", "", struct)
        lines = self.lines(module)
        for i, line in enumerate(lines):
            m = self.AIR.match(line)
            if not m or m[1] != struct:
                continue
            j = i + 1
            while j < len(lines) and lines[j][:1] in (" ", "\t") and lines[j].strip():
                j += 1
            mark = next((k + 1 for k in range(i + 1, j) if f'"{parts[-1]}"' in lines[k]), None)
            return [i + 1, "\n".join(lines[i:j]), [], mark]
        return None


# ---------------------------------------------------------------------------------------------
# English: hand-written in spec/, stamped against the Lean it was read beside

def load_toml(path):
    return tomllib.loads(path.read_text()) if path.exists() else {}


def english(data, thm_groups):
    """Every English entry with its Lean hash, its own hash and its status; and the problems that
    make --check fail."""
    entries, problems = {}, []
    stamps = json.loads(STAMPS.read_text()) if STAMPS.exists() else {}
    thms = {t["name"]: t for t in data["theorems"]}
    defs = data["fingerprints"]

    kinds = load_toml(SPEC / "hypotheses.toml").get("kind", {})
    for key, k in sorted(kinds.items()):
        heads = sorted({b["head"] for t in thms.values() for b in t["binders"]
                        if b["prop"] and b["head"] and any(fnmatch.fnmatchcase(b["head"], p) for p in k.get("heads", []))})
        if not heads:
            problems.append(f"kind:{key} matches no assumption of the checked results")
        lean = digest(*[h + "=" + defs.get(h, "external") for h in heads])
        entries[f"kind:{key}"] = {"lean": lean, "entry": k, "heads": heads}
    # a chip's constraints or a bus assumption that no kind takes would be shown as the result's own condition
    kinded = {h for e in entries.values() for h in e["heads"]}
    problems += [f"{h}: a chip's constraints or bus assumption that no kind in hypotheses.toml takes" for h in sorted(
        {b["head"] for t in thms.values() for b in t["binders"] if b["prop"] and b["head"]
         and re.search(r"allHold|Constraints|_asm$", b["head"].rsplit(".", 1)[-1])} - kinded)]

    for path in sorted(SPEC.glob("*.toml")):
        if path.stem in ("hypotheses", "definitions", "map"):
            continue
        for name, e in load_toml(path).items():
            t = thms.get(name)
            if t is None or thm_groups.get(name) != path.stem:
                problems.append(f"{path.name}: {name} is not a theorem of theorems.d/{path.stem}.txt")
                continue
            binders = {b["name"] for b in t["binders"]}
            for h in e.get("hyp", {}):
                if h not in binders:
                    problems.append(f"{path.name}: {name} has no binder {h}")
            lean = digest(t["signature"], *[b["name"] for b in t["binders"]])
            entries[name] = {"lean": lean, "entry": e}

    for name, e in load_toml(SPEC / "definitions.toml").items():
        if name not in defs:
            problems.append(f"definitions.toml: {name} is not a definition the statements reach")
            continue
        entries[name] = {"lean": defs[name], "entry": e}

    for name, x in entries.items():
        x["english"] = digest(json.dumps(x["entry"], sort_keys=True, ensure_ascii=False))
        s = stamps.get(name)
        x["status"] = ("unreviewed" if s is None else "stale" if s["lean"] != x["lean"] else
                       "edited" if s["english"] != x["english"] else "current")
        if x["status"] == "stale":
            problems.append(f"{name}: English stamped for an earlier statement; re-read it beside the Lean and re-stamp")
        elif x["status"] == "edited":
            problems.append(f"{name}: English edited since it was stamped; re-read it beside the Lean and re-stamp")
        elif x["status"] == "unreviewed":
            problems.append(f"{name}: English not yet stamped")
    for name in stamps:
        if name not in entries:
            problems.append(f"stamps.json: {name} has a stamp but no English entry")
    return entries, problems


# ---------------------------------------------------------------------------------------------
# Assembly

def assemble(reuse):
    data = export(reuse)
    lists = theorem_lists()
    groups = {n: g for g, n in lists}
    sigs = name_lines(CHECK / "signatures.txt")
    axs = name_lines(CHECK / "axioms.txt")
    fps = name_lines(CHECK / "definitions.txt")
    spec_axioms = set((CHECK / "spec-axioms.txt").read_text().split())

    # Gate: the theorems are theorems.d's, each printed as signatures.txt records it.
    names = [t["name"] for t in data["theorems"]]
    if names != [n for _, n in lists]:
        stop("the exported theorems are not the list in theorems.d")
    if set(names) != set(sigs) or set(names) != set(axs):
        stop("theorems.d, signatures.txt and axioms.txt name different theorems")
    for t in data["theorems"]:
        if t["signature"] != sigs[t["name"]]:
            rec, got = sigs[t["name"]], t["signature"]
            i = next((k for k, (a, b) in enumerate(zip(rec, got)) if a != b), min(len(rec), len(got)))
            stop(f"the statement of {t['name']} is not its line in signatures.txt; from character {i}:\n"
                 f"  recorded: …{rec[max(0, i - 40):i + 80]}\n  exported: …{got[max(0, i - 40):i + 80]}")
        if "".join(x[0] for x in t["tokens"]) != t["signature"]:
            stop(f"the tagged statement of {t['name']} does not spell its signature")

    # Gate: the definitions are definitions.txt's.
    mine = {d["name"] for d in data["definitions"]}
    if mine != set(fps):
        stop(f"the definitions the export reaches are not definitions.txt's: "
             f"only exported {sorted(mine - set(fps))[:5]}, only recorded {sorted(set(fps) - mine)[:5]}")
    data["fingerprints"] = fps

    counts = constraint_counts()
    english_entries, problems = english(data, groups)
    return data, lists, groups, axs, spec_axioms, counts, english_entries, problems


def build(reuse, write):
    data, lists, groups, axs, spec_axioms, counts, eng, problems = assemble(reuse)
    defs = {d["name"]: d for d in data["definitions"]}
    thms = {t["name"]: t for t in data["theorems"]}
    ext = {e["name"]: e for e in data["external"]}
    node_of = data["nodeOf"]

    def resolve(c):
        """The entry a constant links to, or None when the data does not hold it."""
        n = node_of.get(c, c)
        if n in defs or n in thms:
            return n
        return c if c in ext else None

    # Gate: every printed token links to something the data holds.
    names, index = [], {}

    def ref(c):
        if c not in index:
            index[c] = len(names)
            names.append(c)
        return index[c]

    def tokens(ts, where):
        out = []
        for x in ts:
            if len(x) == 1:
                out.append(x[0])
            elif "l" in x[1]:
                out.append([x[0], -1] if x[1]["l"] == x[0] else [x[0], x[1]["l"]])
            else:
                target = resolve(x[1]["c"])
                if target is None:
                    stop(f"{where} links {x[1]['c']}, which the data does not hold")
                out.append([x[0], ref(target)])
        return out

    src = Sources()
    meta_sha = sh("git", "rev-parse", "HEAD").strip()

    # what each definition is reached from
    reached = {n: set() for n in defs}
    for t in data["theorems"]:
        todo, seen = list(t["uses"]), set()
        while todo:
            n = todo.pop()
            if n in seen or n not in defs:
                continue
            seen.add(n)
            todo += defs[n]["uses"]
        for n in seen:
            reached[n].add(t["name"])

    def english_of(name):
        x = eng.get(name)
        return None if x is None else {"text": x["entry"], "status": x["status"]}

    theorems = []
    for group, name in lists:
        t = thms[name]
        a = set(filter(None, axs[name].split(",")))
        theorems.append({
            "name": name, "group": group, "module": t["module"], "range": t["range"],
            "doc": t["doc"], "tokens": tokens(t["tokens"], name),
            "binders": [{"name": b["name"], "kind": b["kind"], "prop": b["prop"], "head": b["head"],
                         "tokens": tokens(b["tokens"], name)} for b in t["binders"]],
            "conclusion": tokens(t["conclusion"], name),
            "axioms": sorted(a), "axiomClass": axiom_class(a, spec_axioms),
            "hash": eng.get(name, {}).get("lean") or digest(t["signature"], *[b["name"] for b in t["binders"]]),
            "source": src.slice(t["module"], t["range"], name, resolve, statement_only=True),
            "english": english_of(name)})

    order = {n: i for i, (_, n) in enumerate(lists)}
    aux = re.compile(r"\.(_proof_\d+|match_\d+|_\w+)$")

    def parent_of(n):
        """The declaration an auxiliary one (`._proof_1`, `.match_1`) was made for, if held."""
        m = aux.search(n)
        p = n[: m.start()] if m else None
        return p if p in defs or p in thms else None

    chunks = {}
    for n, d in sorted(defs.items()):
        chunk = chunks.setdefault(d["module"], {"defs": [], "sources": {}})
        sl = src.slice(d["module"], d["range"], n, resolve) if d["range"] else None
        if sl is None and d["range"]:
            sl = src.generator(d["module"], n)
        key, mark = None, None
        if sl and len(sl) == 4:
            # one copy of a generating command for all it generates
            key, mark = f"g{sl[0]}", sl[3]
            chunk["sources"].setdefault(key, sl[:3])
        elif sl:
            # declarations that share a range (a structure and its fields) share one copy
            key = f"{d['range'][0][0]}:{d['range'][0][1]}-{d['range'][1][0]}:{d['range'][1][1]}"
            chunk["sources"].setdefault(key, sl)
        chunk["defs"].append({
            "name": n, "kind": d["kind"], "doc": d["doc"], "tokens": tokens(d["tokens"], n),
            "ctors": d["ctors"], "uses": sorted(d["uses"]), "fingerprint": data["fingerprints"][n],
            "reachedBy": sorted(order[t] for t in reached[n]), "source": key,
            "generated": mark is not None or (key or "").startswith("g") or (sl is None and bool(d["range"])),
            "mark": mark,
            "parent": parent_of(n), "english": english_of(n)})

    pk = packages()

    def external_entry(e):
        root = e["module"].split(".")[0]
        url = None
        if e["range"] and root in pk:
            repo, rev, sub = pk[root]
            path = ("src/" if sub is None else "") + e["module"].replace(".", "/") + ".lean"
            url = f"{repo}/blob/{rev}/{path}#L{e['range'][0][0]}-L{e['range'][1][0]}"
        return {"name": e["name"], "kind": e["kind"], "module": e["module"], "doc": e["doc"],
                "type": e["type"], "url": url}

    defindex = {n: [d["kind"], d["module"], len(reached[n])] for n, d in sorted(defs.items())}
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[1]
    sail = next(p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "LeanRV")
    core = {
        "meta": {"sha": meta_sha, "date": sh("git", "log", "-1", "--format=%cs").strip(),
                 "pin": pin(), "lean": toolchain, "sail": {"url": sail["url"], "rev": sail["rev"]},
                 "repo": "https://github.com/brevis-network/pico-fv",
                 "instructions": soundness_facts.checked(), "constraints": counts,
                 "notations": notations(), "soundness": soundness_sections(),
                 "axiomSets": {"kernel": sorted(soundness_facts.CORE), "compiler": sorted(soundness_facts.COMPILER)}},
        "names": names, "theorems": theorems, "definitions": defindex,
        "external": {n: external_entry(e) for n, e in sorted(ext.items())},
        "kinds": {k.removeprefix("kind:"): {"text": x["entry"], "heads": x["heads"], "status": x["status"]}
                  for k, x in sorted(eng.items()) if k.startswith("kind:")},
        "chunks": sorted(chunks)}

    if not write:
        return problems
    DIST.mkdir(exist_ok=True)
    (DIST / "data").mkdir(exist_ok=True)
    for old in (DIST / "data").glob("*.js"):
        if old.stem not in chunks:
            old.unlink()
    for module, entries in chunks.items():
        # the names table is filled by every chunk too: links in a chunk index the same table
        (DIST / "data" / f"{module}.js").write_text(
            "FV.loaded(" + json.dumps(module) + "," + json.dumps(entries, ensure_ascii=False, separators=(",", ":"),
                                                                    sort_keys=True) + ");\n")
    # names grow while chunks are built; the core is written last
    core["names"] = names
    blob = json.dumps(core, ensure_ascii=False, separators=(",", ":"), sort_keys=True).replace("</", "<\\/")
    # the fonts are inlined, so the page makes no request and still opens from disk
    fonts = "".join(
        f'@font-face{{font-family:Poppins;font-weight:{w};font-display:swap;src:url(data:font/woff2;base64,'
        f'{base64.b64encode((SITE / "fonts" / (f + ".woff2")).read_bytes()).decode()}) format("woff2")}}'
        for w, f in FONTS.items())
    page = (SITE / "template.html").read_text().replace("/*FONTS*/", fonts).replace("/*FV-DATA*/null", blob)
    (DIST / "index.html").write_text(page)
    size = (DIST / "index.html").stat().st_size
    if size > PAGE_LIMIT:
        stop(f"dist/index.html is {size} bytes, over {PAGE_LIMIT}")
    total = sum(p.stat().st_size for p in (DIST / "data").glob("*.js"))
    print(f"dist/index.html {size // 1024} KB; dist/data/ {len(chunks)} files, {total // 1024} KB; "
          f"{len(theorems)} theorems, {len(defs)} definitions, {len(ext)} external; "
          f"{len(src.unlinked)} source references left unlinked (ambiguous, or outside the data)")
    return problems


def stamp(names, reuse):
    data, lists, groups, *_ , eng, problems = assemble(reuse)
    stamps = json.loads(STAMPS.read_text()) if STAMPS.exists() else {}
    for n in names:
        if n not in eng:
            stop(f"{n} has no English entry to stamp")
        stamps[n] = {"lean": eng[n]["lean"], "english": eng[n]["english"]}
        print(f"stamped {n}")
    STAMPS.write_text(json.dumps(stamps, indent=1, sort_keys=True) + "\n")


def main(argv):
    reuse = "--no-export" in argv
    if "--stamp" in argv:
        names = [a for a in argv[argv.index("--stamp") + 1:] if not a.startswith("--")]
        if not names:
            stop("--stamp needs the names to stamp")
        return stamp(names, reuse)
    check = "--check" in argv
    problems = build(reuse, write=not check)
    for p in problems:
        print("ENGLISH " + p)
    if check:
        if problems:
            sys.exit(1)
        print("statements, definitions, constraints, links and English: OK")


if __name__ == "__main__":
    main(sys.argv[1:])
