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

private def isStdlibMod (mod : Name) : Bool :=
  match mod.getRoot with
  | .str .anonymous s => s == "Init" || s == "Std" || s == "Lean" || s == "Lake"
  | _ => false

private def modOfDecl (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      env.header.moduleNames[idx.toNat]
    else Name.anonymous
  | none => Name.anonymous

private def classifyModScope (projectSet : Std.HashSet String) (mod : Name) : String :=
  if projectSet.contains mod.toString then "project"
  else if mod.isAnonymous || isStdlibMod mod then "runtime_tcb"
  else "dependency"

private def scopeRank : String → Nat
  | "project" => 0
  | "dependency" => 1
  | _ => 2

private def fmtExternEntry : ExternEntry → String
  | .standard b fn => if b == `all then fn else s!"{b}:{fn}"
  | .inline b pat => s!"inline({b}): {pat}"
  | .adhoc b => s!"adhoc({b})"
  | .opaque => "opaque"

private def externDetail (env : Environment) (n : Name) : String :=
  match getExternAttrData? env n with
  | some data =>
    let parts := data.entries.map fmtExternEntry
    if parts.isEmpty then "extern" else ", ".intercalate parts
  | none => "extern"

private partial def enclosingDeclName (env : Environment) (n : Name) : Name :=
  match n with
  | .str p s =>
    if (s == "_unsafe_rec" || s.startsWith "match_" || s.startsWith "_proof_" ||
        s.startsWith "_sunfold" || s.startsWith "_cstage") && env.contains p then
      enclosingDeclName env p
    else n
  | _ => n

private partial def collectDeclassReasonsExpr (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let acc :=
      match fn with
      | .const nm _ =>
        if nm == `lcDeclassify || nm == `lcDeclassify._redArg then
          let reasonOpt := args.findSome? fun a =>
            match a with
            | .lit (.strVal s) => some s
            | _ => none
          let r := reasonOpt.getD "<dynamic>"
          if acc.contains r then acc else acc.push r
        else acc
      | _ => acc
    args.foldl (fun a arg => collectDeclassReasonsExpr arg a) (collectDeclassReasonsExpr fn acc)
  | .lam _ t b _ => collectDeclassReasonsExpr b (collectDeclassReasonsExpr t acc)
  | .forallE _ t b _ => collectDeclassReasonsExpr b (collectDeclassReasonsExpr t acc)
  | .letE _ t v b _ => collectDeclassReasonsExpr b (collectDeclassReasonsExpr v (collectDeclassReasonsExpr t acc))
  | .mdata _ inner => collectDeclassReasonsExpr inner acc
  | .proj _ _ inner => collectDeclassReasonsExpr inner acc
  | _ => acc

private def declassifyReasonsOf (ci : ConstantInfo) : Array String :=
  let fromType := collectDeclassReasonsExpr ci.type #[]
  match ci.value? with
  | some v => collectDeclassReasonsExpr v fromType
  | none => fromType

private def isSkippableInternalUnsafe (env : Environment) (n : Name) : Bool :=
  if n.isInternalDetail then true
  else
    let s := n.toString
    if containsSub s "._proof_" || containsSub s "._unsafe_rec" ||
       containsSub s ".match_" || containsSub s ".eq_" ||
       containsSub s ".recOn" || containsSub s ".casesOn" ||
       containsSub s ".noConfusion" || containsSub s ".brecOn" ||
       containsSub s ".below" || containsSub s ".ibelow" ||
       containsSub s ".sizeOf_spec" || containsSub s ".injEq" ||
       containsSub s ".inj" then true
    else
      match env.find? n with
      | some (.ctorInfo _) | some (.recInfo _) => true
      | _ => false

private structure TrustPointRec where
  name : String
  category : String
  scope : String
  module : String
  file : String
  line : Nat
  detail : String
  via : Array String
  deriving ToJson

private structure TrustCountsRec where
  total : Nat := 0
  externCount : Nat := 0
  unsafeCount : Nat := 0
  implementedByCount : Nat := 0
  declassifyCount : Nat := 0
  axiomCount : Nat := 0
  deriving ToJson

private def countTrustRecs (tps : Array TrustPointRec) : TrustCountsRec :=
  tps.foldl (init := {}) fun acc tp =>
    { total := acc.total + 1
      externCount := acc.externCount + if tp.category == "extern" then 1 else 0
      unsafeCount := acc.unsafeCount + if tp.category == "unsafe" then 1 else 0
      implementedByCount := acc.implementedByCount + if tp.category == "implemented_by" then 1 else 0
      declassifyCount := acc.declassifyCount + if tp.category == "declassify" then 1 else 0
      axiomCount := acc.axiomCount + if tp.category == "axiom" then 1 else 0 }

private def reconstructVia (parent : Std.HashMap Name (Option Name)) (target : Name) : Array String := Id.run do
  let mut rev : Array String := #[]
  let mut cur := target
  for _ in [:32] do
    match parent.get? cur with
    | some (some p) =>
      rev := rev.push cur.toString
      cur := p
    | some none =>
      if !rev.isEmpty then rev := rev.push cur.toString
      break
    | none => break
  return rev.reverse

private def collectTrustPoints (env : Environment) (projectSet : Std.HashSet String)
    (roots : Array Name) : Array TrustPointRec := Id.run do
  -- BFS over kernel dependencies + implemented_by + partial _unsafe_rec
  let mut parent : Std.HashMap Name (Option Name) := {}
  let mut queue : Array Name := #[]
  for r in roots do
    if !parent.contains r then
      parent := parent.insert r none
      queue := queue.push r
  let mut qHead : Nat := 0
  while qHead < queue.size do
    let cur := queue[qHead]!
    qHead := qHead + 1
    if let some impl := Compiler.getImplementedBy? env cur then
      if !parent.contains impl then
        parent := parent.insert impl (some cur)
        queue := queue.push impl
    let ur := cur ++ `_unsafe_rec
    if env.contains ur && !parent.contains ur then
      parent := parent.insert ur (some cur)
      queue := queue.push ur
    if let some ci := env.find? cur then
      for u in ci.getUsedConstantsAsSet do
        if !parent.contains u then
          parent := parent.insert u (some cur)
          queue := queue.push u

  let mut out : Array TrustPointRec := #[]
  let mut seenKey : Std.HashSet (String × String) := {}
  let mut declassReasons : Std.HashMap Name (Array String × Array String) := {}

  let mkLoc (nm orig : Name) : (String × String × Nat) :=
    let mod := modOfDecl env nm
    let modStr := if mod.isAnonymous then "" else mod.toString
    let file := if mod.isAnonymous then "" else modToRelLean mod
    let line := match Lean.declRangeExt.find? env nm with
      | some rs => rs.selectionRange.pos.line
      | none =>
        match Lean.declRangeExt.find? env orig with
        | some rs => rs.selectionRange.pos.line
        | none => 0
    (modStr, file, line)

  for n in queue do
    if n == `lcDeclassify || n == `lcDeclassify._redArg then continue
    let some ci := env.find? n | continue
    let via := reconstructVia parent n
    let mod := modOfDecl env n
    let baseScope := classifyModScope projectSet mod
    let (modStr, file, line) := mkLoc n n

    -- 1. extern
    if !n.isInternalDetail && (isExtern env n || (getExternAttrData? env n).isSome) then
      let key := (n.toString, "extern")
      if !seenKey.contains key then
        seenKey := seenKey.insert key
        out := out.push {
          name := n.toString, category := "extern", scope := baseScope
          module := modStr, file, line, detail := externDetail env n, via
        }

    -- 2. unsafe
    if ci.isUnsafe && !isSkippableInternalUnsafe env n then
      let key := (n.toString, "unsafe")
      if !seenKey.contains key then
        seenKey := seenKey.insert key
        out := out.push {
          name := n.toString, category := "unsafe", scope := baseScope
          module := modStr, file, line, detail := s!"unsafe {kindOfInfo env ci}", via
        }

    -- 3. implemented_by
    if let some target := Compiler.getImplementedBy? env n then
      let key := (n.toString, "implemented_by")
      if !seenKey.contains key then
        seenKey := seenKey.insert key
        out := out.push {
          name := n.toString, category := "implemented_by", scope := baseScope
          module := modStr, file, line, detail := s!"implemented_by {target}", via
        }

    -- 4. declassify% (attributed to enclosing user decl when inside _unsafe_rec / match_N)
    let used := ci.getUsedConstantsAsSet
    if used.contains `lcDeclassify || used.contains `lcDeclassify._redArg then
      let disp := enclosingDeclName env n
      let reasons := declassifyReasonsOf ci
      let (prevR, prevVia) := declassReasons.getD disp (#[], via)
      let mergedR := reasons.foldl (fun acc r => if acc.contains r then acc else acc.push r) prevR
      let chosenVia := if prevVia.isEmpty || via.size < prevVia.size then via else prevVia
      declassReasons := declassReasons.insert disp (mergedR, chosenVia)

    -- 5. non-standard axiom
    if let .axiomInfo _ := ci then
      if !isStdAxiom n.toString then
        let axScope :=
          if baseScope != "runtime_tcb" then baseScope
          else
            let callerScope := match parent.get? n with
              | some (some p) => classifyModScope projectSet (modOfDecl env p)
              | _ => "runtime_tcb"
            if callerScope != "runtime_tcb" then callerScope
            else if n == ``sorryAx then "project"
            else "runtime_tcb"
        let key := (n.toString, "axiom")
        if !seenKey.contains key then
          seenKey := seenKey.insert key
          let det := if n == ``sorryAx then "sorryAx" else "non-standard axiom"
          out := out.push {
            name := n.toString, category := "axiom", scope := axScope
            module := modStr, file, line, detail := det, via
          }

  -- Emit merged declassify% entries
  for (disp, (reasons, via)) in declassReasons.toList do
    let key := (disp.toString, "declassify")
    if !seenKey.contains key then
      seenKey := seenKey.insert key
      let mod := modOfDecl env disp
      let sc := classifyModScope projectSet mod
      let (modStr, file, line) := mkLoc disp disp
      let det :=
        if reasons.isEmpty then "declassify%"
        else "reason: " ++ ", ".intercalate reasons.toList
      out := out.push {
        name := disp.toString, category := "declassify", scope := sc
        module := modStr, file, line, detail := det, via
      }

  return out.qsort fun a b =>
    let ra := scopeRank a.scope
    let rb := scopeRank b.scope
    if ra != rb then ra < rb
    else if a.category != b.category then a.category < b.category
    else a.name < b.name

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

  let roots := projectNames.map (·.1)
  let trustPoints := collectTrustPoints env projectSet roots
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
    ("nonStandardAxiomDecls", toJson (nonStdDecls.qsort (· < ·))),
    ("trustPoints", toJson trustPoints)
  ]
  return (idxJson, recsSorted)

private def buildTrustPoints (root : System.FilePath) (entryOpt : Option String)
    (includeRuntimeTcb : Bool) : IO (Except String (Json × Bool × Array TrustPointRec)) := do
  let (env, loadedMods, _notes) ← loadProjectEnv
  let projectSet : Std.HashSet String := loadedMods.foldl (fun s m => s.insert m.toString) {}
  let mut projectNames : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if !projectSet.contains mod.toString then continue
    let md := env.header.moduleData[i]!
    for ci in md.constants do
      if isUserDecl env ci.name then
        projectNames := projectNames.push ci.name

  let (roots, resolvedEntry) ← match entryOpt with
    | none => pure (projectNames, none)
    | some target =>
      let exact := target.toName
      if env.contains exact then
        pure (#[exact], some exact.toString)
      else
        match projectNames.find? (fun n => n.toString == target || n.toString.endsWith ("." ++ target)) with
        | some n => pure (#[n], some n.toString)
        | none => return .error s!"declaration not found: {target}"

  let allPoints := collectTrustPoints env projectSet roots
  let projPts := allPoints.filter (·.scope == "project")
  let depPts := allPoints.filter (·.scope == "dependency")
  let tcbPts := allPoints.filter (·.scope == "runtime_tcb")
  let shown := if includeRuntimeTcb then allPoints else allPoints.filter (·.scope != "runtime_tcb")
  let projCounts := countTrustRecs projPts
  let depCounts := countTrustRecs depPts
  let tcbCounts := countTrustRecs tcbPts
  let totalCounts := countTrustRecs shown
  let clean := projCounts.total == 0 && depCounts.total == 0

  let project := root.fileName.getD "project"
  let toolchain ←
    if ← (root / "lean-toolchain").pathExists then
      pure (← IO.FS.readFile (root / "lean-toolchain")).trimAscii.toString
    else pure ""
  let repJson := Json.mkObj [
    ("project", toJson project),
    ("root", toJson root.toString),
    ("toolchain", toJson toolchain),
    ("entry", toJson resolvedEntry),
    ("includeRuntimeTcb", toJson includeRuntimeTcb),
    ("clean", toJson clean),
    ("projectCounts", toJson projCounts),
    ("dependencyCounts", toJson depCounts),
    ("runtimeTcbCounts", toJson tcbCounts),
    ("totalCounts", toJson totalCounts),
    ("trustPoints", toJson shown)
  ]
  return .ok (repJson, clean, shown)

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

private def parseEntryFlag : List String → Option String
  | "--entry" :: v :: _ => some v
  | _ :: rest => parseEntryFlag rest
  | [] => none

private def usage : String :=
  "usage:\n" ++
  "  Inspect.lean index [--json]\n" ++
  "  Inspect.lean show <name|File.lean:line> [--json]\n" ++
  "  Inspect.lean tree <name> [--up] [--depth N] [--json]\n" ++
  "  Inspect.lean axioms [name] [--strict] [--json]\n" ++
  "  Inspect.lean trust-points [entry] [--entry <name>] [--project-only] [--strict] [--json]"

def run (args : List String) : IO UInt32 := do
  let root ← IO.currentDir
  let asJson := args.contains "--json"
  let strict := args.contains "--strict"
  let projectOnly := args.contains "--project-only"
  let up := args.contains "--up"
  let depth := parseDepth args
  let entryFlag := parseEntryFlag args
  let rec posArgs : List String → List String
    | "--depth" :: _ :: tl => posArgs tl
    | "--entry" :: _ :: tl => posArgs tl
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
  | "trust-points" :: rest =>
    let entryOpt := entryFlag.orElse fun _ => rest.head?
    match ← buildTrustPoints root entryOpt (!projectOnly) with
    | .error msg =>
      IO.eprintln s!"sourcecheck: {msg}"
      return 1
    | .ok (repJson, clean, shown) =>
      if asJson then
        IO.println repJson.pretty
      else
        let proj := shown.filter (·.scope == "project")
        let deps := shown.filter (·.scope == "dependency")
        let tcb := shown.filter (·.scope == "runtime_tcb")
        let label := entryOpt.getD (root.fileName.getD "project")
        IO.println s!"trust-points ({label}): {proj.size} project, {deps.size} dependency, {tcb.size} runtime_tcb [{if clean then "CLEAN" else "TRUST_POINTS_FOUND"}]"
        for tp in shown do
          let loc := if tp.line > 0 then s!" ({tp.file}:{tp.line})" else if !tp.module.isEmpty then s!" ({tp.module})" else ""
          IO.println s!"  [{tp.scope}] {tp.category} {tp.name}{loc} — {tp.detail}"
      return if strict && !clean then 1 else 0
  | _ =>
    IO.eprintln usage
    return 2

end SourceCheckInspect

def main (args : List String) : IO UInt32 := SourceCheckInspect.run args
