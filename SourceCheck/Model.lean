import Lean.Data.Json
import Std.Data.HashMap

/-! # SourceCheck.Model

Unified JSON data model for `lean-sourcecheck`, combining:
- Lean declaration/proof/axiom index (`IndexSnapshot` from `SourceCheck/Inspect.lean`)
- Multi-language LOC and McCabe CRAP scores (`clocrap --json`)
- Lean 4 branch coverage and Cognitive CRAP scores (`leancov` `coverage.json`)

This module is pure Lean with no external dependencies so both the robot-friendly CLI
and the LeanNative GUI share the exact same schema and invariants. -/

namespace SourceCheck
open Lean

def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

def isStandardAxiom (name : String) : Bool :=
  standardAxioms.contains name

structure DeclInfo where
  name : String
  kind : String
  module : String
  file : String
  line : Nat
  endLine : Nat
  statement : String
  doc : String := ""
  sorryHere : Bool := false
  hasSorry : Bool := false
  axioms : Array String := #[]
  nonStandardAxioms : Array String := #[]
  deps : Array String := #[]
  usedBy : Array String := #[]
  deriving Repr, Inhabited, ToJson, FromJson

/-- A single trust boundary / TCB point reachable in a Lean 4 package or entry point.
Categories: `"extern"`, `"unsafe"`, `"implemented_by"`, `"declassify"`, `"axiom"`.
Scopes: `"project"` (workspace module), `"dependency"` (external package), `"runtime_tcb"` (Init/Std/Lean/Lake). -/
structure TrustPoint where
  name : String
  category : String
  scope : String
  module : String := ""
  file : String := ""
  line : Nat := 0
  detail : String := ""
  via : Array String := #[]
  deriving Repr, Inhabited, ToJson, FromJson, BEq

structure TrustPointCounts where
  total : Nat := 0
  externCount : Nat := 0
  unsafeCount : Nat := 0
  implementedByCount : Nat := 0
  declassifyCount : Nat := 0
  axiomCount : Nat := 0
  deriving Repr, Inhabited, ToJson, FromJson, BEq

def computeTrustPointCounts (tps : Array TrustPoint) : TrustPointCounts :=
  tps.foldl (init := {}) fun acc tp =>
    { total := acc.total + 1
      externCount := acc.externCount + if tp.category == "extern" then 1 else 0
      unsafeCount := acc.unsafeCount + if tp.category == "unsafe" then 1 else 0
      implementedByCount := acc.implementedByCount + if tp.category == "implemented_by" then 1 else 0
      declassifyCount := acc.declassifyCount + if tp.category == "declassify" then 1 else 0
      axiomCount := acc.axiomCount + if tp.category == "axiom" then 1 else 0 }

structure TrustPointsReport where
  project : String
  root : String
  toolchain : String := ""
  entry : Option String := none
  includeRuntimeTcb : Bool := true
  clean : Bool := true
  projectCounts : TrustPointCounts := {}
  dependencyCounts : TrustPointCounts := {}
  runtimeTcbCounts : TrustPointCounts := {}
  totalCounts : TrustPointCounts := {}
  trustPoints : Array TrustPoint := #[]
  deriving Repr, Inhabited, ToJson, FromJson

def buildTrustPointsReport
    (project root toolchain : String)
    (entry : Option String)
    (includeRuntimeTcb : Bool)
    (allPoints : Array TrustPoint) : TrustPointsReport :=
  let projPts := allPoints.filter (·.scope == "project")
  let depPts := allPoints.filter (·.scope == "dependency")
  let tcbPts := allPoints.filter (·.scope == "runtime_tcb")
  let shown := if includeRuntimeTcb then allPoints else allPoints.filter (·.scope != "runtime_tcb")
  let projectCounts := computeTrustPointCounts projPts
  let dependencyCounts := computeTrustPointCounts depPts
  let runtimeTcbCounts := computeTrustPointCounts tcbPts
  let totalCounts := computeTrustPointCounts shown
  { project
    root
    toolchain
    entry
    includeRuntimeTcb
    clean := projectCounts.total == 0 && dependencyCounts.total == 0
    projectCounts
    dependencyCounts
    runtimeTcbCounts
    totalCounts
    trustPoints := shown }

structure IndexSnapshot where
  project : String
  root : String
  toolchain : String := ""
  modules : Array String := #[]
  declarations : Array DeclInfo := #[]
  topLevel : Array String := #[]
  sorries : Array String := #[]
  projectAxioms : Array String := #[]
  nonStandardAxiomDecls : Array String := #[]
  trustPoints : Array TrustPoint := #[]
  deriving Repr, Inhabited, ToJson

instance : FromJson IndexSnapshot where
  fromJson? j := do
    let project ← j.getObjValAs? String "project"
    let root ← j.getObjValAs? String "root"
    let toolchain := (j.getObjValAs? String "toolchain").toOption.getD ""
    let modules := (j.getObjValAs? (Array String) "modules").toOption.getD #[]
    let declarations := (j.getObjValAs? (Array DeclInfo) "declarations").toOption.getD #[]
    let topLevel := (j.getObjValAs? (Array String) "topLevel").toOption.getD #[]
    let sorries := (j.getObjValAs? (Array String) "sorries").toOption.getD #[]
    let projectAxioms := (j.getObjValAs? (Array String) "projectAxioms").toOption.getD #[]
    let nonStandardAxiomDecls := (j.getObjValAs? (Array String) "nonStandardAxiomDecls").toOption.getD #[]
    let trustPoints := (j.getObjValAs? (Array TrustPoint) "trustPoints").toOption.getD #[]
    return {
      project, root, toolchain, modules, declarations, topLevel,
      sorries, projectAxioms, nonStandardAxiomDecls, trustPoints
    }

def IndexSnapshot.isClean (idx : IndexSnapshot) : Bool :=
  idx.sorries.isEmpty && idx.nonStandardAxiomDecls.isEmpty

structure LangLoc where
  language : String
  files : Nat
  blank : Nat
  comment : Nat
  code : Nat
  deriving Repr, Inhabited, ToJson, FromJson

structure LocSummary where
  totalFiles : Nat
  totalBlank : Nat
  totalComment : Nat
  totalCode : Nat
  languages : Array LangLoc := #[]
  deriving Repr, Inhabited, ToJson, FromJson

structure CovSummary where
  sitesTotal : Nat
  sitesHit : Nat
  branchCov : Float
  linesTotal : Nat
  linesHit : Nat
  lineCov : Float
  functionsTotal : Nat
  functionsHit : Nat
  maxCrap : Float
  maxCogCrap : Float
  avgCrap : Float
  avgCogCrap : Float
  crapOver30 : Nat
  cogCrapOver30 : Nat
  deriving Repr, Inhabited, ToJson, FromJson

structure FuncMetric where
  name : String
  file : String
  line : Nat
  endLine : Nat
  cc : Nat
  cognitive : Option Nat := none
  coverage : Option Float := none
  crap : Option Float := none
  cogCrap : Option Float := none
  unused : Bool := false
  uncoveredLines : Array Nat := #[]
  source : String := "clocrap"
  deriving Repr, Inhabited, ToJson, FromJson

def FuncMetric.rankCrap (f : FuncMetric) : Option Float :=
  f.crap.orElse fun _ => f.cogCrap

def FuncMetric.isOver (f : FuncMetric) (threshold : Float) : Bool :=
  (f.crap.any (· > threshold)) || (f.cogCrap.any (· > threshold))

structure Snapshot where
  project : String
  root : String
  toolchain : String := ""
  threshold : Float := 30.0
  index : Option IndexSnapshot := none
  loc : Option LocSummary := none
  cov : Option CovSummary := none
  functions : Array FuncMetric := #[]
  notes : Array String := #[]
  deriving Repr, Inhabited, ToJson, FromJson

def Snapshot.overThreshold (s : Snapshot) : Nat :=
  s.functions.foldl (fun acc f => if f.isOver s.threshold then acc + 1 else acc) 0

/-- True iff an index was collected and contains zero `sorry` declarations and zero
declarations resting on non-standard axioms. -/
def Snapshot.auditClean (s : Snapshot) : Bool :=
  match s.index with
  | some idx => idx.isClean
  | none => false

def Snapshot.allTrustPoints (s : Snapshot) : Array TrustPoint :=
  (s.index.map (·.trustPoints)).getD #[]

def Snapshot.nonTcbTrustPoints (s : Snapshot) : Array TrustPoint :=
  s.allTrustPoints.filter (·.scope != "runtime_tcb")

def Snapshot.trustPointsClean (s : Snapshot) : Bool :=
  match s.index with
  | some idx => !idx.trustPoints.any (·.scope != "runtime_tcb")
  | none => false

def normalizeRelPath (p : String) : String :=
  let s := p.replace "\\" "/"
  if s.startsWith "./" then (s.drop 2).toString else s

def declTail (name : String) : String :=
  match name.splitOn "." |>.reverse with
  | t :: _ => t
  | [] => name

def Snapshot.findMetricForDecl (s : Snapshot) (decl : DeclInfo) : Option FuncMetric :=
  -- 1. Exact declaration name match
  match s.functions.find? (fun f => f.name == decl.name) with
  | some m => some m
  | none =>
    let norm := normalizeRelPath decl.file
    -- 2. Exact (file, line) match
    match if decl.line > 0 then s.functions.find? (fun f => normalizeRelPath f.file == norm && f.line == decl.line) else none with
    | some m => some m
    | none =>
      -- 3. Tightest line span containing decl.line in the same file
      let spanMatch :=
        if decl.line == 0 then none
        else
          s.functions.foldl (init := (none : Option (Nat × FuncMetric))) fun best f =>
            if normalizeRelPath f.file == norm && f.line > 0 && f.endLine >= f.line && f.line <= decl.line && decl.line <= f.endLine then
              let span := f.endLine - f.line
              match best with
              | none => some (span, f)
              | some (b, _) => if span < b then some (span, f) else best
            else best
      match spanMatch with
      | some (_, m) => some m
      | none =>
        -- 4. Unique suffix match within same file
        let tail := declTail decl.name
        s.functions.find? fun f =>
          declTail f.name == tail && (normalizeRelPath f.file == norm || norm.endsWith (normalizeRelPath f.file))

private def jsonNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD d

private def jsonStr (j : Json) (k : String) (d : String := "") : String :=
  (j.getObjValAs? String k).toOption.getD d

private def jsonBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD d

private def jsonFloat? (j : Json) (k : String) : Option Float :=
  match j.getObjVal? k with
  | .error _ => none
  | .ok .null => none
  | .ok v =>
    match v.getNum? with
    | .ok n => some n.toFloat
    | .error _ => none

private def jsonFloat (j : Json) (k : String) (d : Float := 0.0) : Float :=
  (jsonFloat? j k).getD d

private def jsonNat? (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .error _ => none
  | .ok .null => none
  | .ok v => (v.getNat?).toOption

def parseClocrapJson (j : Json) : Except String (LocSummary × Array FuncMetric) := do
  let total ← j.getObjVal? "total"
  let langsArr := match j.getObjVal? "languages" with
    | .ok (.arr xs) => xs
    | _ => #[]
  let languages := langsArr.map fun l =>
    { language := jsonStr l "language"
      files := jsonNat l "files"
      blank := jsonNat l "blank"
      comment := jsonNat l "comment"
      code := jsonNat l "code" }
  let loc : LocSummary :=
    { totalFiles := jsonNat total "files"
      totalBlank := jsonNat total "blank"
      totalComment := jsonNat total "comment"
      totalCode := jsonNat total "code"
      languages }
  let funcsArr := match j.getObjVal? "functions" with
    | .ok fobj =>
      match fobj.getObjVal? "functions" with
      | .ok (.arr xs) => xs
      | _ => #[]
    | _ => #[]
  let funcs := funcsArr.map fun f =>
    { name := jsonStr f "name"
      file := normalizeRelPath (jsonStr f "path")
      line := jsonNat f "line"
      endLine := jsonNat f "end_line"
      cc := jsonNat f "complexity"
      cognitive := none
      coverage := jsonFloat? f "coverage"
      crap := jsonFloat? f "crap"
      cogCrap := none
      unused := jsonBool f "unused"
      uncoveredLines := #[]
      source := "clocrap" }
  return (loc, funcs)

def parseLeancovJson (j : Json) : Except String (CovSummary × Array FuncMetric) := do
  let cov : CovSummary :=
    { sitesTotal := jsonNat j "sitesTotal"
      sitesHit := jsonNat j "sitesHit"
      branchCov := jsonFloat j "branchCov"
      linesTotal := jsonNat j "linesTotal"
      linesHit := jsonNat j "linesHit"
      lineCov := jsonFloat j "lineCov"
      functionsTotal := jsonNat j "functionsTotal"
      functionsHit := jsonNat j "functionsHit"
      maxCrap := jsonFloat j "maxCrap"
      maxCogCrap := jsonFloat j "maxCogCrap"
      avgCrap := jsonFloat j "avgCrap"
      avgCogCrap := jsonFloat j "avgCogCrap"
      crapOver30 := jsonNat j "crapOver30"
      cogCrapOver30 := jsonNat j "cogCrapOver30" }
  let funcsArr := match j.getObjVal? "functions" with
    | .ok (.arr xs) => xs
    | _ => #[]
  let funcs := funcsArr.map fun f =>
    let uncov := match f.getObjVal? "uncoveredLines" with
      | .ok (.arr xs) => xs.filterMap fun v => (v.getNat?).toOption
      | _ => #[]
    { name := jsonStr f "name"
      file := normalizeRelPath (jsonStr f "file")
      line := jsonNat f "line"
      endLine := jsonNat f "endLine"
      cc := jsonNat f "cc"
      cognitive := jsonNat? f "cognitive"
      coverage := jsonFloat? f "branchCov"
      crap := jsonFloat? f "crap"
      cogCrap := jsonFloat? f "cogCrap"
      unused := false
      uncoveredLines := uncov
      source := "leancov" }
  return (cov, funcs)

private def funcOrder (a b : FuncMetric) : Bool :=
  let ca := a.rankCrap.getD (-1.0)
  let cb := b.rankCrap.getD (-1.0)
  if ca != cb then ca > cb
  else if a.cc != b.cc then a.cc > b.cc
  else if a.file != b.file then a.file < b.file
  else a.line < b.line

def mergeFunctions (leancovFuncs clocrapFuncs : Array FuncMetric) : Array FuncMetric := Id.run do
  let mut merged := leancovFuncs
  let mut byFileName : Std.HashMap (String × String) Nat := {}
  let mut byNameLine : Std.HashMap (String × Nat) Nat := {}
  for i in [:merged.size] do
    let f := merged[i]!
    byFileName := byFileName.insert (normalizeRelPath f.file, f.name) i
    byNameLine := byNameLine.insert (f.name, f.line) i
  for cf in clocrapFuncs do
    let nf := normalizeRelPath cf.file
    let hit := (byFileName.get? (nf, cf.name)).orElse fun _ => byNameLine.get? (cf.name, cf.line)
    match hit with
    | some i =>
      let m := merged[i]!
      let updated : FuncMetric :=
        { m with
          unused := cf.unused
          coverage := m.coverage.orElse fun _ => cf.coverage
          crap := m.crap.orElse fun _ => cf.crap
          cc := if m.cc == 0 then cf.cc else m.cc
          endLine := if m.endLine == 0 then cf.endLine else m.endLine
          source := "both" }
      merged := merged.set! i updated
    | none =>
      let idx := merged.size
      let normCf := { cf with file := nf }
      byFileName := byFileName.insert (nf, cf.name) idx
      byNameLine := byNameLine.insert (cf.name, cf.line) idx
      merged := merged.push normCf
  return merged.qsort funcOrder

def mergeSnapshot
    (project root toolchain : String)
    (threshold : Float)
    (idx : Option IndexSnapshot)
    (clocrapJson : Option Json)
    (leancovJson : Option Json)
    (initialNotes : Array String := #[]) : Snapshot := Id.run do
  let mut notes := initialNotes
  let mut loc : Option LocSummary := none
  let mut cfuncs : Array FuncMetric := #[]
  if let some cj := clocrapJson then
    match parseClocrapJson cj with
    | .ok (l, fs) => loc := some l; cfuncs := fs
    | .error e => notes := notes.push s!"clocrap parse error: {e}"
  let mut cov : Option CovSummary := none
  let mut lfuncs : Array FuncMetric := #[]
  if let some lj := leancovJson then
    match parseLeancovJson lj with
    | .ok (c, fs) => cov := some c; lfuncs := fs
    | .error e => notes := notes.push s!"leancov parse error: {e}"
  let functions := mergeFunctions lfuncs cfuncs
  return { project, root, toolchain, threshold, index := idx, loc, cov, functions, notes }

def fmtPct (ratio : Float) : String :=
  let pct := if ratio <= 1.0 then ratio * 100.0 else ratio
  let tenths := (pct * 10.0 + 0.5).toUInt64.toNat
  s!"{tenths / 10}.{tenths % 10}%"

def fmtScore (x : Float) : String :=
  let neg := x < 0.0
  let ax := if neg then -x else x
  let tenths := (ax * 10.0 + 0.5).toUInt64.toNat
  s!"{if neg then "-" else ""}{tenths / 10}.{tenths % 10}"

end SourceCheck
