import PicoFV64

/-! Writes the data of the statement explorer as one JSON file: for each theorem named in
`scripts/fv-check/theorems.d/*.txt` (or in `PICOFV_EXPORT_NAMES`, comma-separated), its
statement printed as `Report.lean` prints it, with each token tagged by the constant or local
it stands for; the same statement split into its binders and its conclusion; and its source
range. Run from the repository root with `lake env lean site/Export.lean`; the output path
comes from `PICOFV_EXPORT_OUT` (default `site/export.json`). Reads the compiled build; proves
and changes nothing.

The namespaces opened below are those `Report.lean` opens where it prints, so that names are
shortened the same way and the printed statement equals its line in `signatures.txt`. -/

open Lean Elab Command Meta

namespace FVExport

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

/-- `e` printed and tagged at line width `w`. -/
def tagged (e : Expr) (w : Nat) : MetaM Widget.CodeWithInfos :=
  -- `pp.tagAppFns` tags the constant at the head of each application; it adds tags only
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

/-- Width at which binders and conclusions are laid out for reading. -/
def readWidth : Nat := 90

def theoremJson (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let whole ← tagged ci.type 100000
  let (rows, concl) ← forallTelescope ci.type fun xs body => do
    let rows ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return Json.mkObj [
        ("name", toString d.userName.eraseMacroScopes),
        ("kind", binderKind d.binderInfo),
        ("prop", ← isProp d.type),
        ("tokens", tokensJson (tokens (← tagged d.type readWidth) false))]
    return (rows, tokensJson (tokens (← tagged body readWidth) false))
  let mods := env.header.moduleNames
  let mod := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?) |>.getD .anonymous
  let r ← findDeclarationRanges? n
  let pos := fun (p : Lean.Position) => Json.arr #[p.line, p.column]
  return Json.mkObj [
    ("name", toString n),
    ("module", toString mod),
    ("range", match r with
      | some r => Json.arr #[pos r.range.pos, pos r.range.endPos]
      | none => Json.null),
    ("doc", (← findDocString? env n).getD ""),
    ("signature", (whole.stripTags).replace "\n" " "),
    ("tokens", tokensJson (tokens whole true)),
    ("binders", Json.arr rows),
    ("conclusion", concl),
    ("uses", Json.arr <| ci.type.getUsedConstants.map (Json.str ∘ toString))]

end FVExport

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
  let mut thms := #[]
  for line in names do
    let n := line.toName
    match env.find? n with
    | none => throwError "{n} is named in theorems.d but is not in the build"
    | some ci => thms := thms.push (← liftTermElabM (FVExport.theoremJson env n ci))
  IO.FS.writeFile out (Json.mkObj [("theorems", Json.arr thms)]).compress
  IO.println s!"exported {thms.size} theorems in {(← IO.monoMsNow) - t0} ms"

#fv_export "scripts/fv-check/theorems.d"
