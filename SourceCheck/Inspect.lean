import Lean

/-! # SourceCheck.Inspect

Self-contained Lean 4 reflection script runnable inside ANY built Lean 4 project via:

```bash
lake env lean --run /path/to/SourceCheck/Inspect.lean index --json
lake env lean --run /path/to/SourceCheck/Inspect.lean show My.Decl --json
lake env lean --run /path/to/SourceCheck/Inspect.lean tree My.Decl [--up] [--depth 3] --json
lake env lean --run /path/to/SourceCheck/Inspect.lean axioms [--strict] --json
```

It imports ONLY `Lean` so it works with whatever Lean toolchain the target project pins,
requiring zero `require` or `import` edits to the inspected project. -/

namespace SourceCheckInspect
open Lean

private def stdAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

private def isStdAxiom (s : String) : Bool := stdAxioms.contains s

private def kindOfInfo (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ =>
    if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .defnInfo _ => "def"

private def containsSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def isUserDecl (env : Environment) (n : Name) : Bool :=
  if n.isInternalDetail then false
  else
    let s := n.toString
    if containsSub s "._proof_" || containsSub s "._unsafe_rec" ||
       containsSub s ".match_" || containsSub s ".eq_" ||
       containsSub s ".recOn" || containsSub s ".casesOn" ||
       containsSub s ".noConfusion" || containsSub s ".brecOn" ||
       containsSub s ".below" || containsSub s ".ibelow" ||
       containsSub s ".sizeOf_spec" || containsSub s ".injEq" ||
       containsSub s ".inj" || containsSub s ".mk.sizeOf_spec" then false
    else
      match env.find? n with
      | some (.ctorInfo _) | some (.recInfo _) => false
      | some _ => true
      | none => false

private def modToRelLean (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString)) ++ ".lean"

private partial def findOleans (root : System.FilePath) (dir : System.FilePath)
    (acc : Array Name := #[]) : IO (Array Name) := do
  if !(← dir.pathExists) then return acc
  let mut out := acc
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then
      out ← findOleans root p out
    else if p.extension == some "olean" then
      let rel := p.toString.drop root.toString.length |>.toString
      let rel := if rel.startsWith "/" then (rel.drop 1).toString else rel
      let stem := (rel.dropEnd ".olean".length).toString
      let parts := stem.splitOn "/" |>.filter (!·.isEmpty)
      if !parts.isEmpty then
        let modName := parts.foldl (fun n seg => Name.str n seg) Name.anonymous
        out := out.push modName
  return out

private def discoverProjectModules : IO (Array Name) := do
  let oleanRoot : System.FilePath := ".lake" / "build" / "lib" / "lean"
  let mods ← findOleans oleanRoot oleanRoot
  return mods.qsort (fun a b => a.toString < b.toString)

private def tryImport (mods : Array Name) : IO (Except String Environment) := do
  try
    let imports := mods.map fun m => ({ module := m } : Import)
    let env ← importModules imports {}
    return .ok env
  catch e =>
    return .error e.toString

/-- Load all discovered project modules, dropping any single module that clashes (e.g. two
executables both declaring `main`). -/
private def loadProjectEnv : IO (Environment × Array Name × Array String) := do
  initSearchPath (← findSysroot)
  let mods ← discoverProjectModules
  if mods.isEmpty then
    throw <| IO.userError "no built .olean modules found in .lake/build/lib/lean (run `lake build` first)"
  match ← tryImport mods with
  | .ok env => return (env, mods, #[])
  | .error _ =>
    let mut kept : Array Name := #[]
    let mut skipped : Array String := #[]
    for m in mods do
      match ← tryImport (kept.push m) with
      | .ok _ => kept := kept.push m
      | .error err =>
        skipped := skipped.push s!"skipped {m}: {err.take 120}"
    if kept.isEmpty then
      throw <| IO.userError "failed to load any project .olean module"
    let env ← importModules (kept.map ({ module := · })) {}
    return (env, kept, skipped)

private def ppType (env : Environment) (e : Expr) : IO String := do
  let ctx : Core.Context := { fileName := "<sourcecheck>", fileMap := default }
  let st : Core.State := { env }
  try
    let (fmt, _) ← (Meta.ppExpr e |>.run' {} {}).toIO ctx st
    return fmt.pretty 100
  catch _ =>
    return toString e

private partial def collectAxiomsDfs (env : Environment) :
    List Name → Std.HashSet Name → Array String → Array String
  | [], _, acc => acc
  | n :: rest, seen, acc =>
    if seen.contains n then
      collectAxiomsDfs env rest seen acc
    else
      let seen := seen.insert n
      match env.find? n with
      | none => collectAxiomsDfs env rest seen acc
      | some (.axiomInfo _) => collectAxiomsDfs env rest seen (acc.push n.toString)
      | some ci =>
        let next := ci.getUsedConstantsAsSet.toList ++ rest
        collectAxiomsDfs env next seen acc

private def collectAxiomsOf (env : Environment) (n : Name) : Array String :=
  (collectAxiomsDfs env [n] {} #[]).qsort (· < ·)

private def resolveModFile (root : System.FilePath) (mod : Name) : IO String := do
  let rel := modToRelLean mod
  if ← (root / rel).pathExists then return rel
  return rel

private structure DeclRec where
  name : String
  kind : String
  module : String
  file : String
  line : Nat
  endLine : Nat
  statement : String
  doc : String
  sorryHere : Bool
  hasSorry : Bool
  axioms : Array String
  nonStandardAxioms : Array String
  deps : Array String
  usedBy : Array String
  deriving ToJson

private def buildIndex (root : System.FilePath) : IO (Json × Array DeclRec) := do
  let (env, loadedMods, _notes) ← loadProjectEnv
  let projectSet : Std.HashSet String := loadedMods.foldl (fun s m => s.insert m.toString) {}
  -- Gather project declarations
  let mut projectNames : Array (Name × Name × ConstantInfo) := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if !projectSet.contains mod.toString then continue
    let md := env.header.moduleData[i]!
    for ci in md.constants do
      if isUserDecl env ci.name then
        projectNames := projectNames.push (ci.name, mod, ci)
  let nameSet : Std.HashSet Name := projectNames.foldl (fun s (n, _, _) => s.insert n) {}

  -- Build dependency edges within project
  let mut depMap : Std.HashMap Name (Array Name) := {}
  let mut revMap : Std.HashMap Name (Array Name) := {}
  for (n, _, ci) in projectNames do
    let used := ci.getUsedConstantsAsSet.toArray.filter (fun u => u != n && nameSet.contains u)
    let usedSorted := used.qsort (fun a b => a.toString < b.toString)
    depMap := depMap.insert n usedSorted
    for u in usedSorted do
      revMap := revMap.insert u ((revMap.getD u #[]).push n)

  -- Assemble records
  let mut recs : Array DeclRec := #[]
  let mut topLevel : Array String := #[]
  let mut sorries : Array String := #[]
  let mut projectAxioms : Array String := #[]
  let mut nonStdDecls : Array String := #[]

  for (n, mod, ci) in projectNames do
    let kind := kindOfInfo env ci
    let file ← resolveModFile root mod
    let (line, endLine) := match Lean.declRangeExt.find? env n with
      | some rs => (rs.selectionRange.pos.line, rs.range.endPos.line)
      | none => (0, 0)
    let stmt ← ppType env ci.type
    let doc := (← Lean.findDocString? env n).getD ""
    let directUsed := ci.getUsedConstantsAsSet
    let sorryHere := directUsed.contains ``sorryAx
    let ax := collectAxiomsOf env n
    let hasSorry := sorryHere || ax.contains "sorryAx"
    let nonStd := ax.filter (fun a => !isStdAxiom a)
    let deps := (depMap.getD n #[]).map (·.toString)
    let usedBy := ((revMap.getD n #[]).qsort (fun a b => a.toString < b.toString)).map (·.toString)
    recs := recs.push {
      name := n.toString
      kind
      module := mod.toString
      file
      line
      endLine
      statement := stmt
      doc
      sorryHere
      hasSorry
      axioms := ax
      nonStandardAxioms := nonStd
      deps
      usedBy
    }
    if kind == "theorem" && usedBy.isEmpty then topLevel := topLevel.push n.toString
    if hasSorry then sorries := sorries.push n.toString
    if kind == "axiom" then projectAxioms := projectAxioms.push n.toString
    if !nonStd.isEmpty then nonStdDecls := nonStdDecls.push n.toString

  let recsSorted := recs.qsort (fun a b => a.name < b.name)
  let project := root.fileName.getD "project"
  let toolchain ←
    if ← (root / "lean-toolchain").pathExists then
      pure (← IO.FS.readFile (root / "lean-toolchain")).trimAscii.toString
    else pure ""
  let idxJson := Json.mkObj [
    ("project", toJson project),
    ("root", toJson root.toString),
    ("toolchain", toJson toolchain),
    ("modules", toJson (loadedMods.map (·.toString))),
    ("declarations", toJson recsSorted),
    ("topLevel", toJson (topLevel.qsort (· < ·))),
    ("sorries", toJson (sorries.qsort (· < ·))),
    ("projectAxioms", toJson (projectAxioms.qsort (· < ·))),
    ("nonStandardAxiomDecls", toJson (nonStdDecls.qsort (· < ·)))
  ]
  return (idxJson, recsSorted)

private def findTarget (recs : Array DeclRec) (target : String) : Option DeclRec :=
  match target.splitOn ":" with
  | [filePart, lineStr] =>
    match lineStr.toNat? with
    | some ln =>
      let norm := filePart.replace "\\" "/"
      let inFile := recs.filter fun r =>
        r.file == norm || norm.endsWith r.file || r.file.endsWith norm
      match inFile.find? (fun r => r.line == ln) with
      | some r => some r
      | none => inFile.find? (fun r => r.line > 0 && r.line <= ln && ln <= r.endLine)
    | none => recs.find? (fun r => r.name == target)
  | _ =>
    (recs.find? (fun r => r.name == target)).orElse fun _ =>
      recs.find? (fun r => r.name.endsWith ("." ++ target))

private partial def buildTree (byName : Std.HashMap String DeclRec) (up : Bool) (depth : Nat)
    (seen : Std.HashSet String) (name : String) : Json :=
  let nextSeen := seen.insert name
  let children :=
    if depth == 0 then #[]
    else
      match byName.get? name with
      | none => #[]
      | some r =>
        let kids := if up then r.usedBy else r.deps
        kids.filter (!nextSeen.contains ·) |>.map (buildTree byName up (depth - 1) nextSeen)
  let kind := (byName.get? name).map (·.kind) |>.getD "external"
  Json.mkObj [
    ("name", toJson name),
    ("kind", toJson kind),
    ("children", Json.arr children)
  ]

private def parseDepth (args : List String) : Nat :=
  match args with
  | "--depth" :: v :: _ => v.toNat?.getD 3
  | _ :: rest => parseDepth rest
  | [] => 3

private def usage : String :=
  "usage:\n" ++
  "  Inspect.lean index [--json]\n" ++
  "  Inspect.lean show <name|File.lean:line> [--json]\n" ++
  "  Inspect.lean tree <name> [--up] [--depth N] [--json]\n" ++
  "  Inspect.lean axioms [name] [--strict] [--json]"

def run (args : List String) : IO UInt32 := do
  let root ← IO.currentDir
  let asJson := args.contains "--json"
  let strict := args.contains "--strict"
  let up := args.contains "--up"
  let depth := parseDepth args
  let rec posArgs : List String → List String
    | "--depth" :: _ :: tl => posArgs tl
    | a :: tl => if a.startsWith "--" then posArgs tl else a :: posArgs tl
    | [] => []
  let words := posArgs args
  match words with
  | ["index"] =>
    let (idxJson, recs) ← buildIndex root
    if asJson then
      IO.println idxJson.compress
    else
      let sorries := recs.filter (·.hasSorry) |>.size
      let nonStd := recs.filter (!·.nonStandardAxioms.isEmpty) |>.size
      IO.println s!"{root.fileName.getD "project"}: {recs.size} declarations, {sorries} with sorry, {nonStd} non-standard axiom"
    return 0
  | ["show", target] =>
    let (_, recs) ← buildIndex root
    match findTarget recs target with
    | none => IO.eprintln s!"sourcecheck: declaration not found: {target}"; return 1
    | some r =>
      if asJson then
        IO.println (toJson r).pretty
      else
        IO.println s!"{r.kind} {r.name}  ({r.file}:{r.line})"
        IO.println s!"  : {r.statement}"
        if !r.nonStandardAxioms.isEmpty then
          IO.println s!"  non-standard axioms: {", ".intercalate r.nonStandardAxioms.toList}"
        IO.println s!"  deps ({r.deps.size}), usedBy ({r.usedBy.size})"
      return 0
  | ["tree", target] =>
    let (_, recs) ← buildIndex root
    match findTarget recs target with
    | none => IO.eprintln s!"sourcecheck: declaration not found: {target}"; return 1
    | some r =>
      let byName := recs.foldl (fun m d => m.insert d.name d) ({} : Std.HashMap String DeclRec)
      let t := buildTree byName up depth {} r.name
      if asJson then
        IO.println t.pretty
      else
        IO.println t.pretty
      return 0
  | "axioms" :: rest =>
    let (_, recs) ← buildIndex root
    let target := rest.head?
    let selected :=
      match target with
      | some t =>
        match findTarget recs t with
        | some r => #[r]
        | none => #[]
      | none => recs.filter (fun r => r.hasSorry || !r.nonStandardAxioms.isEmpty || r.kind == "axiom")
    if target.isSome && selected.isEmpty then
      IO.eprintln s!"sourcecheck: declaration not found: {target.get!}"; return 1
    let bad := selected.any (fun r => r.hasSorry || !r.nonStandardAxioms.isEmpty)
    if asJson then
      IO.println (Json.mkObj [
        ("clean", toJson (!bad)),
        ("declarations", toJson selected)
      ]).pretty
    else
      if selected.isEmpty then
        IO.println "clean: no sorry and no non-standard axioms"
      else
        for r in selected do
          IO.println s!"{r.kind} {r.name} ({r.file}:{r.line}): {", ".intercalate r.nonStandardAxioms.toList}"
    return if strict && bad then 1 else 0
  | _ =>
    IO.eprintln usage
    return 2

end SourceCheckInspect

def main (args : List String) : IO UInt32 := SourceCheckInspect.run args
