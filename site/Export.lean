import PicoFV64

/-! Writes the data of the statement explorer as one JSON file. Run from the repository root
with `lake env lean site/Export.lean`; the output path comes from `PICOFV_EXPORT_OUT` (default
`site/export.json`). Reads the compiled build; proves and changes nothing.

- `theorems`: each theorem named in `scripts/fv-check/theorems.d/*.txt` (or in
  `PICOFV_EXPORT_NAMES`, comma-separated), its statement printed as `Report.lean` prints it,
  with each token tagged by the constant or local it stands for, and the same statement split
  into its binders and its conclusion.
- `definitions`: every constant of this repository the statements reach, walked as
  `Report.lean` walks it for `definitions.txt` (statements and definition bodies, never
  proofs; constructors and recursors folded into their inductive type), with its printed type.
- `external`: every constant of a dependency that those expressions name, with its type as
  plain text and its source range.
- `nodeOf`: for each constructor or member of an inductive group, the name it is folded into.

The namespaces opened below are those `Report.lean` opens where it prints, so that names are
shortened the same way and a printed statement equals its line in `signatures.txt`. The walk
repeats `Report.lean`'s; `site/build.py` stops when the two differ. -/

open Lean Elab Command Meta

namespace FVExport

/-- Whether `n` was declared in this repository, as in `Report.lean`. -/
def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let root := env.header.moduleNames[i.toNat]!.getRoot
    root == `PicoFV || root == `PicoFV64
  | none => false

/-- The node a local constant is listed under, as in `Report.lean`. -/
def node (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.inductInfo i) => i.all.head!
  | some (.ctorInfo c) =>
    match env.find? c.induct with
    | some (.inductInfo i) => i.all.head!
    | _ => c.induct
  | some (.recInfo r) => r.all.head!
  | _ => n

/-- The expressions a node covers, as in `Report.lean`; a kind it rejects covers nothing here,
and the set comparison in `build.py` reports it. -/
def nodeExprs (env : Environment) (n : Name) : List Expr :=
  match env.find? n with
  | some (.defnInfo d) => [d.type, d.value]
  | some (.thmInfo t) => [t.type]
  | some (.inductInfo i) => i.all.flatMap fun m =>
      match env.find? m with
      | some (.inductInfo j) => j.type :: j.ctors.filterMap fun c => (env.find? c).map (·.type)
      | _ => []
  | _ => []

/-- The constants an expression names, projections' structures included, as in `Report.lean`. -/
partial def usedConstants (e : Expr) : StateM (Std.HashSet ExprStructEq × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, out) => (seen.insert e, out)
  match e with
  | .const c _ => modify fun (seen, out) => (seen, out.insert c)
  | .proj s _ b => modify (fun (seen, out) => (seen, out.insert s)); usedConstants b
  | .app f a => usedConstants f; usedConstants a
  | .lam _ t b _ | .forallE _ t b _ => usedConstants t; usedConstants b
  | .letE _ t v b _ => usedConstants t; usedConstants v; usedConstants b
  | .mdata _ b => usedConstants b
  | _ => pure ()

def constantsOf (es : List Expr) : NameSet :=
  (es.foldlM (fun _ e => usedConstants e) () |>.run ({}, {})).2.2

/-- What a printed token stands for: a constant, a local, or nothing. -/
def refOf (i : Widget.SubexprInfo) : Option Json :=
  match i.info.val.info with
  | .ofTermInfo ti =>
    match ti.expr with
    | .const n _ => some (Json.mkObj [("c", toString n)])
    | .fvar id => (ti.lctx.find? id).map fun d =>
        Json.mkObj [("l", toString d.userName.eraseMacroScopes)]
    | _ => none
  | _ => none

/-- The printed text as `[text, ref]` pairs, each text under its innermost tag; adjacent
pieces with the same ref are merged. Newlines become spaces, as in `Report.lean`, when
`oneLine` is set. -/
partial def tokens (tt : Widget.CodeWithInfos) (oneLine : Bool) : Array (String × Option Json) :=
  let rec go (t : Widget.CodeWithInfos) (cur : Option Json) (acc : Array (String × Option Json)) :=
    match t with
    | .text s =>
      let s := if oneLine then s.replace "\n" " " else s
      if s.isEmpty then acc else
      match acc.back? with
      | some (p, r) => if r == cur then acc.pop.push (p ++ s, r) else acc.push (s, cur)
      | none => acc.push (s, cur)
    | .append ts => ts.foldl (fun a t => go t cur a) acc
    | .tag i t => go t ((refOf i).orElse fun _ => cur) acc
  go tt none #[]

def tokensJson (ts : Array (String × Option Json)) : Json :=
  Json.arr <| ts.map fun (s, r) => match r with
    | some r => Json.arr #[Json.str s, r]
    | none => Json.arr #[Json.str s]

/-- `e` printed and tagged at line width `w`. `pp.tagAppFns` tags the constant at the head of
each application; it adds tags and leaves the text as `ppExpr` prints it. -/
def tagged (e : Expr) (w : Nat) : MetaM Widget.CodeWithInfos :=
  withOptions (·.setBool `pp.tagAppFns true) do
  let ⟨fmt, infos⟩ ← PrettyPrinter.ppExprWithInfos e
  let ctx : ContextInfo := {
    env := (← getEnv), mctx := (← getMCtx), options := (← getOptions),
    currNamespace := (← getCurrNamespace), openDecls := (← getOpenDecls),
    fileMap := default, ngen := (← getNGen) }
  Widget.tagCodeInfos ctx infos (Widget.TaggedText.prettyTagged fmt (w := w))

def binderKind : BinderInfo → String
  | .default => "explicit" | .implicit => "implicit"
  | .strictImplicit => "strict" | .instImplicit => "instance"

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient"

/-- Width at which binders, conclusions and types are laid out for reading. -/
def readWidth : Nat := 90

def moduleOf (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i.toNat]?) |>.getD .anonymous

/-- The fields every exported constant has: name, kind, module, source range, docstring. -/
def common (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM (List (String × Json)) := do
  let r ← findDeclarationRanges? n
  let pos := fun (p : Lean.Position) => Json.arr #[p.line, p.column]
  return [
    ("name", toString n),
    ("kind", kindOf env n ci),
    ("module", toString (moduleOf env n)),
    ("range", match r with
      | some r => Json.arr #[pos r.range.pos, pos r.range.endPos]
      | none => Json.null),
    ("doc", (← findDocString? env n).getD "")]

def theoremJson (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let whole ← tagged ci.type 100000
  let (rows, concl) ← forallTelescope ci.type fun xs body => do
    let rows ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      let prop ← isProp d.type
      -- the constant a hypothesis is about, under its own `∀`s: what its kind is read from
      let head ← if prop then
          forallTelescope d.type fun _ b => pure (b.getAppFn.constName?.map toString)
        else pure none
      return Json.mkObj [
        ("name", toString d.userName.eraseMacroScopes),
        ("kind", binderKind d.binderInfo),
        ("prop", prop),
        ("head", match head with | some h => Json.str h | none => Json.null),
        ("tokens", tokensJson (tokens (← tagged d.type readWidth) false))]
    return (rows, tokensJson (tokens (← tagged body readWidth) false))
  return Json.mkObj <| (← common env n ci) ++ [
    ("signature", Json.str ((whole.stripTags).replace "\n" " ")),
    ("tokens", tokensJson (tokens whole true)),
    ("binders", Json.arr rows),
    ("conclusion", concl),
    ("uses", Json.arr <| (constantsOf [ci.type]).toArray.filter (isLocal env) |>.map
      (Json.str ∘ toString ∘ node env))]

def definitionJson (env : Environment) (n : Name) (ci : ConstantInfo) (uses : Array Name) :
    MetaM Json := do
  let ctors := match ci with
    | .inductInfo i => i.all.toArray.flatMap fun m => match env.find? m with
        | some (.inductInfo j) => j.ctors.toArray
        | _ => #[]
    | _ => #[]
  return Json.mkObj <| (← common env n ci) ++ [
    ("tokens", tokensJson (tokens (← tagged ci.type readWidth) false)),
    ("ctors", Json.arr (ctors.map (Json.str ∘ toString))),
    ("uses", Json.arr (uses.map (Json.str ∘ toString)))]

def externalJson (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  return Json.mkObj <| (← common env n ci) ++ [
    ("type", Json.str ((← ppExpr ci.type).pretty readWidth))]

end FVExport

open FVExport in
elab "#fv_export " dir:str : command => do
  let t0 ← IO.monoMsNow
  let names ← match (← IO.getEnv "PICOFV_EXPORT_NAMES") with
    | some s => pure ((s.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray
    | none => do
      let files := (← System.FilePath.readDir dir.getString).map (·.path)
        |>.filter (·.extension == some "txt") |>.qsort (·.toString < ·.toString)
      let mut names := #[]
      for file in files do
        names := names ++ ((← IO.FS.lines file).map (·.trimAscii.toString) |>.filter (· ≠ ""))
      pure names
  let out := (← IO.getEnv "PICOFV_EXPORT_OUT").getD "site/export.json"
  let env ← getEnv
  -- theorems, and the local nodes their statements name
  let mut thms := #[]
  let mut todo : Array Name := #[]
  for line in names do
    let n := line.toName
    let some ci := env.find? n | throwError "{n} is named in theorems.d but is not in the build"
    thms := thms.push (← liftTermElabM (theoremJson env n ci))
    for c in ci.type.getUsedConstants do
      if isLocal env c then todo := todo.push (node env c)
  -- the closure, as `Report.lean` walks it
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut deps : NameMap (Array Name) := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let ds := (constantsOf (nodeExprs env n)).toArray.filter (isLocal env)
      |>.map (node env) |>.filter (· != n)
    let ds := (ds.foldl (·.insert ·) ({} : NameSet)).toArray
    deps := deps.insert n ds
    todo := todo ++ ds
  let sorted := order.qsort (·.toString < ·.toString)
  let mut defs := #[]
  let mut external : NameSet := {}
  let mut nodeOf : Array (String × Json) := #[]
  for n in sorted do
    let some ci := env.find? n | throwError "{n} is reached but is not in the environment"
    defs := defs.push (← liftTermElabM (definitionJson env n ci (deps.find? n |>.getD #[])))
    for c in constantsOf (nodeExprs env n) do
      if isLocal env c then
        if node env c != c then nodeOf := nodeOf.push (toString c, Json.str (toString (node env c)))
      else external := external.insert c
  for n in names do
    for c in constantsOf [(env.find? n.toName).get!.type] do
      if !isLocal env c then external := external.insert c
  let mut exts := #[]
  for n in external.toArray.qsort (·.toString < ·.toString) do
    if let some ci := env.find? n then exts := exts.push (← liftTermElabM (externalJson env n ci))
  IO.FS.writeFile out (Json.mkObj [
    ("theorems", Json.arr thms), ("definitions", Json.arr defs),
    ("external", Json.arr exts), ("nodeOf", Json.mkObj nodeOf.toList)]).compress
  IO.println s!"exported {thms.size} theorems, {defs.size} definitions, {exts.size} external \
    constants in {(← IO.monoMsNow) - t0} ms"

#fv_export "scripts/fv-check/theorems.d"
