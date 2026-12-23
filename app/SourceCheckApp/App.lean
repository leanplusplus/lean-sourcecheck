import LeanNative.Native
import SourceCheck.Model
import SourceCheck.Cli

/-! # SourceCheckApp.App

Pure-Lean Elm-architecture GUI for `lean-sourcecheck`, rendered via LeanNative
(Mac Catalyst + iOS). All analysis runs in the robot-friendly CLI (`sourcecheck`),
which writes a unified `Snapshot` JSON file; this GUI explores that snapshot visually
with tabs for Overview, Explore, Axioms, CRAP & Coverage, and Trust Points, plus clickable
declaration navigation (dependencies, dependents, and trust-point witness paths). -/

namespace SourceCheckApp
open LeanNative LeanNative.Native Lean SourceCheck

structure Model where
  snapshot : Option Snapshot := none
  snapshotPath : String := ""
  projectPathInput : String := ""
  /-- 0 = Overview, 1 = Explore, 2 = Axioms, 3 = CRAP, 4 = Trust Points -/
  tab : Nat := 0
  search : String := ""
  /-- 0 = All, 1 = Theorems, 2 = Defs, 3 = Axioms, 4 = Sorries -/
  kindFilter : Nat := 0
  /-- 0 = All, 1 = Extern, 2 = Unsafe, 3 = Implemented By, 4 = Declassify, 5 = Axiom -/
  trustCategoryFilter : Nat := 0
  showRuntimeTcb : Bool := false
  onlyOverThreshold : Bool := false
  /-- Stack of open declaration names for Back navigation (head is currently shown). -/
  history : List String := []
  status : String := ""
  loading : Bool := false
  deriving Inhabited

inductive Host where
  | loaded (path : String) (res : Except String Snapshot)

inductive Msg where
  | selectTab (t : Nat)
  | setSearch (s : String)
  | setKindFilter (k : Nat)
  | setTrustCategory (c : Nat)
  | setShowRuntimeTcb (b : Bool)
  | setOnlyOver (b : Bool)
  | setProjectPath (s : String)
  | setSnapshotPath (s : String)
  | openDecl (name : String)
  | back
  | reload
  | scanProject
  | host (h : Host)

inductive Cmd where
  | loadSnapshot (path : String)
  | scanProject (dir : String)
  deriving ToJson

def clampTab (t : Nat) : Nat := if t < 5 then t else 0
def clampKind (k : Nat) : Nat := if k < 5 then k else 0
def clampTrustCategory (c : Nat) : Nat := if c < 6 then c else 0

def kindName : Nat → String
  | 1 => "theorem"
  | 2 => "def"
  | 3 => "axiom"
  | 4 => "sorry"
  | _ => "all"

def trustCategoryName : Nat → String
  | 1 => "extern"
  | 2 => "unsafe"
  | 3 => "implemented_by"
  | 4 => "declassify"
  | 5 => "axiom"
  | _ => "all"

def update : Msg → Model → Model
  | .selectTab t, m => { m with tab := clampTab t }
  | .setSearch s, m => { m with search := s }
  | .setKindFilter k, m => { m with kindFilter := clampKind k }
  | .setTrustCategory c, m => { m with trustCategoryFilter := clampTrustCategory c }
  | .setShowRuntimeTcb b, m => { m with showRuntimeTcb := b }
  | .setOnlyOver b, m => { m with onlyOverThreshold := b }
  | .setProjectPath s, m => { m with projectPathInput := s }
  | .setSnapshotPath s, m => { m with snapshotPath := s }
  | .openDecl name, m => { m with history := name :: m.history }
  | .back, m => { m with history := m.history.tail }
  | .reload, m => { m with loading := true, status := "Loading snapshot…" }
  | .scanProject, m =>
    if m.projectPathInput.trimAscii.isEmpty then
      { m with status := "Enter a project path first" }
    else
      { m with loading := true, status := s!"Scanning {m.projectPathInput}…" }
  | .host (.loaded path (.ok snap)), m =>
    { m with
      snapshot := some snap
      snapshotPath := path
      projectPathInput := if m.projectPathInput.isEmpty then snap.root else m.projectPathInput
      loading := false
      history := []
      status := s!"Loaded {snap.project}" }
  | .host (.loaded path (.error err)), m =>
    { m with
      snapshotPath := path
      loading := false
      status := s!"Load error: {err}" }

def cmds : Msg → Model → List Cmd
  | .reload, m => if m.snapshotPath.isEmpty then [] else [.loadSnapshot m.snapshotPath]
  | .scanProject, m =>
    let p := m.projectPathInput.trimAscii.toString
    if p.isEmpty then [] else [.scanProject p]
  | _, _ => []

private def findDecl (snap : Snapshot) (name : String) : Option DeclInfo :=
  match snap.index with
  | some idx => idx.declarations.find? (fun d => d.name == name)
  | none => none

private def declView (snap : Snapshot) (d : DeclInfo) : Html Msg :=
  let metricSection :=
    match snap.findMetricForDecl d with
    | none => []
    | some fm =>
      let crapStr := fm.rankCrap.map fmtScore |>.getD "—"
      let cogStr := fm.cogCrap.map fmtScore |>.getD "—"
      let covStr := fm.coverage.map fmtPct |>.getD "—"
      [ .section "Metrics" (if fm.unused then "Flagged as unused by clocrap." else "")
          ([ .labeled "CRAP" crapStr
           , .labeled "Cognitive CRAP" cogStr
           , .labeled "McCabe CC" (toString fm.cc)
           , .labeled "Coverage" covStr ]
           ++ (if fm.uncoveredLines.isEmpty then []
               else [ .labeled "Uncovered lines" (toString fm.uncoveredLines.size) ])) ]
  let axiomRows :=
    if d.hasSorry then
      [ .text "Contains sorry" .headline ]
    else if !d.nonStandardAxioms.isEmpty then
      [ .labeled "Non-standard axioms" (", ".intercalate d.nonStandardAxioms.toList) ]
    else
      [ .text "Clean (standard axioms only)" .body ]
  let axiomSection :=
    [ .section "Axioms & Verification"
        (if d.axioms.isEmpty then "No axioms recorded."
         else "All axioms: " ++ ", ".intercalate d.axioms.toList)
        axiomRows ]
  let declTps := snap.allTrustPoints.filter (fun tp => tp.name == d.name)
  let trustSection :=
    if declTps.isEmpty then []
    else
      [ .section s!"Trust Points ({declTps.size})" ""
          (declTps.toList.map fun tp =>
            .labeled s!"{tp.category} [{tp.scope}]" tp.detail) ]
  let depButtons :=
    if d.deps.isEmpty then [ .text "None inside this project." .caption ]
    else d.deps.toList.take 80 |>.map fun n => .button n .plain (some (.openDecl n))
  let usedButtons :=
    if d.usedBy.isEmpty then [ .text "Nothing inside this project uses it." .caption ]
    else d.usedBy.toList.take 80 |>.map fun n => .button n .plain (some (.openDecl n))
  let docItems := if d.doc.isEmpty then [] else [ .text d.doc .body ]
  .screen d.name (some .back)
    [ .list
      ([ .section "Declaration" s!"{d.file}:{d.line}–{d.endLine}"
           ([ .labeled "Kind" d.kind
            , .labeled "Module" d.module
            , .text d.statement .body ] ++ docItems) ]
       ++ metricSection
       ++ trustSection
       ++ axiomSection
       ++ [ .section s!"Dependencies ({d.deps.size})" "" depButtons
          , .section s!"Used by ({d.usedBy.size})" "" usedButtons ]) ]

private def overviewScreen (m : Model) : Html Msg :=
  let loaderSection :=
    .section "Project" m.status
      [ .input .plain "Project path" "/path/to/lean-project" m.projectPathInput Msg.setProjectPath (some .scanProject)
      , .row [ .button "Scan project" .primary (some .scanProject), .spacer
             , .button "Reload snapshot" .plain (some .reload) ] ]
  match m.snapshot with
  | none =>
    .screen "Lean SourceCheck" none
      [ .list
        [ loaderSection
        , .empty "No snapshot loaded" "doc.text.magnifyingglass"
            "Run `lean-sourcecheck snapshot <project>` or enter a built Lean project path above."
            [] ] ]
  | some snap =>
    let badge := if snap.auditClean then "CLEAN" else "NEEDS ATTENTION"
    let decls := (snap.index.map (·.declarations.size)).getD 0
    let sorries := (snap.index.map (·.sorries.size)).getD 0
    let nonStd := (snap.index.map (·.nonStandardAxiomDecls.size)).getD 0
    let nonTcbTps := snap.nonTcbTrustPoints.size
    let tcbTps := (snap.allTrustPoints.filter (·.scope == "runtime_tcb")).size
    let trustText :=
      if snap.index.isNone then "—"
      else if nonTcbTps == 0 then s!"Clean (0 proj/dep · {tcbTps} TCB)"
      else s!"{nonTcbTps} proj/dep · {tcbTps} TCB"
    let locText := snap.loc.map (fun l => s!"{l.totalCode} code ({l.totalFiles} files)") |>.getD "—"
    let covText := snap.cov.map (fun c => s!"branch {fmtPct c.branchCov} · line {fmtPct c.lineCov}") |>.getD "—"
    let topResults :=
      match snap.index with
      | none => []
      | some idx =>
        if idx.topLevel.isEmpty then []
        else
          [ .section s!"Top-level theorems ({idx.topLevel.size})" ""
              (idx.topLevel.toList.take 25 |>.map fun n => .button n .plain (some (.openDecl n))) ]
    let langRows :=
      match snap.loc with
      | none => []
      | some l =>
        if l.languages.isEmpty then []
        else
          [ .section "Lines of Code" ""
              (l.languages.toList.map fun lc => .labeled lc.language s!"{lc.code} ({lc.files} files)") ]
    .screen snap.project none
      [ .list
        ([ loaderSection
         , .section "Summary" s!"Toolchain: {snap.toolchain}"
             [ .labeled "Axiom Audit" badge
             , .labeled "Trust Points" trustText
             , .labeled "Declarations" (toString decls)
             , .labeled "Sorries" (toString sorries)
             , .labeled "Non-standard axioms" (toString nonStd)
             , .labeled "LOC" locText
             , .labeled "Coverage" covText
             , .labeled s!"Over CRAP {fmtScore snap.threshold}" s!"{snap.overThreshold} / {snap.functions.size}" ] ]
         ++ topResults
         ++ langRows) ]

private def exploreScreen (m : Model) : Html Msg :=
  match m.snapshot with
  | none =>
    .screen "Explore" none [ .empty "No snapshot loaded" "magnifyingglass" "Load a snapshot on Overview first." [] ]
  | some snap =>
    let filtered := Cli.filterDecls snap (kindName m.kindFilter) m.search
    let rows :=
      if filtered.isEmpty then [ .text "No matching declarations." .caption ]
      else filtered.toList.take 80 |>.map fun d =>
        let tag := if d.hasSorry then " [sorry]" else if !d.nonStandardAxioms.isEmpty then " [axiom]" else ""
        .button s!"{d.kind} {d.name}{tag}" .plain (some (.openDecl d.name))
    .screen "Explore" none
      [ .list
        [ .section "Filter" s!"Showing {min filtered.size 80} of {filtered.size}"
            [ .input .plain "Search" "Name, module, or file" m.search Msg.setSearch none
            , .picker "Kind" ["All", "Theorems", "Defs", "Axioms", "Sorries"] m.kindFilter Msg.setKindFilter ]
        , .section "Declarations" "" rows ] ]

private def axiomsScreen (m : Model) : Html Msg :=
  match m.snapshot with
  | none =>
    .screen "Axioms" none [ .empty "No snapshot loaded" "exclamationmark.shield" "Load a snapshot on Overview first." [] ]
  | some snap =>
    match snap.index with
    | none =>
      .screen "Axioms" none [ .empty "No Lean index" "info.circle" "Run snapshot without --no-index." [] ]
    | some idx =>
      let sorryRows :=
        if idx.sorries.isEmpty then [ .text "None." .body ]
        else idx.sorries.toList.take 80 |>.map fun n => .button n .plain (some (.openDecl n))
      let nonStdRows :=
        if idx.nonStandardAxiomDecls.isEmpty then [ .text "None." .body ]
        else idx.nonStandardAxiomDecls.toList.take 80 |>.map fun n => .button n .plain (some (.openDecl n))
      let axRows :=
        if idx.projectAxioms.isEmpty then [ .text "None." .body ]
        else idx.projectAxioms.toList.take 80 |>.map fun n => .button n .plain (some (.openDecl n))
      .screen "Axioms" none
        [ .list
          [ .section s!"Sorries ({idx.sorries.size})" "" sorryRows
          , .section s!"Non-standard axiom dependents ({idx.nonStandardAxiomDecls.size})"
              "Standard axioms are propext, Classical.choice, Quot.sound." nonStdRows
          , .section s!"Project axioms ({idx.projectAxioms.size})" "" axRows ] ]

private def crapScreen (m : Model) : Html Msg :=
  match m.snapshot with
  | none =>
    .screen "CRAP & Coverage" none [ .empty "No snapshot loaded" "chart.bar" "Load a snapshot on Overview first." [] ]
  | some snap =>
    let filtered := Cli.filterMetrics snap m.search m.onlyOverThreshold
    let rows :=
      if filtered.isEmpty then [ .text "No scored functions match." .caption ]
      else filtered.toList.take 80 |>.map fun f =>
        let cs := f.rankCrap.map fmtScore |>.getD "—"
        let cov := f.coverage.map fmtPct |>.getD "—"
        let unused := if f.unused then " UNUSED" else ""
        .button s!"CRAP {cs} · CC {f.cc} · {cov} — {f.name}{unused}" .plain (some (.openDecl f.name))
    let covCard :=
      match snap.cov with
      | none => []
      | some c =>
        [ .section "LeanCov Summary" ""
            [ .labeled "Branch coverage" s!"{fmtPct c.branchCov} ({c.sitesHit}/{c.sitesTotal})"
            , .labeled "Line coverage" s!"{fmtPct c.lineCov} ({c.linesHit}/{c.linesTotal})"
            , .labeled "Max CRAP / Cog" s!"{fmtScore c.maxCrap} / {fmtScore c.maxCogCrap}" ] ]
    .screen "CRAP & Coverage" none
      [ .list
        ([ .section "Filter" s!"Showing {min filtered.size 80} of {filtered.size} (threshold {fmtScore snap.threshold})"
             [ .input .plain "Search" "Function or file" m.search Msg.setSearch none
             , .toggle "Only above threshold" m.onlyOverThreshold Msg.setOnlyOver ] ]
         ++ covCard
         ++ [ .section "Functions" "" rows ]) ]

private def trustPointDetailView (tps : Array TrustPoint) (name : String) : Html Msg :=
  let first := tps[0]!
  let loc := if first.line > 0 then s!"{first.file}:{first.line}" else first.module
  let catRows := tps.toList.map fun tp =>
    .labeled s!"{tp.category} [{tp.scope}]" tp.detail
  let viaRows :=
    if first.via.isEmpty then [ .text "Direct project root." .caption ]
    else first.via.toList.take 32 |>.map fun n => .button n .plain (some (.openDecl n))
  .screen name (some .back)
    [ .list
      [ .section "Trust Point" loc
          ([ .labeled "Module" first.module
           , .labeled "Scope" first.scope ] ++ catRows)
      , .section s!"Reachability Path ({first.via.size})" "" viaRows ] ]

private def trustPointsScreen (m : Model) : Html Msg :=
  match m.snapshot with
  | none =>
    .screen "Trust Points" none [ .empty "No snapshot loaded" "lock.shield" "Load a snapshot on Overview first." [] ]
  | some snap =>
    match snap.index with
    | none =>
      .screen "Trust Points" none [ .empty "No Lean index" "info.circle" "Run snapshot without --no-index." [] ]
    | some _ =>
      let allPts := snap.allTrustPoints
      let projCounts := computeTrustPointCounts (allPts.filter (·.scope == "project"))
      let depCounts := computeTrustPointCounts (allPts.filter (·.scope == "dependency"))
      let tcbCounts := computeTrustPointCounts (allPts.filter (·.scope == "runtime_tcb"))
      let activePts := if m.showRuntimeTcb then allPts else allPts.filter (·.scope != "runtime_tcb")
      let activeCounts := computeTrustPointCounts activePts
      let filtered := Cli.filterTrustPoints snap (trustCategoryName m.trustCategoryFilter) m.showRuntimeTcb m.search
      let rows :=
        if filtered.isEmpty then
          [ .text (if m.showRuntimeTcb then "No matching trust points."
                   else "No project or dependency trust points match. Toggle Runtime TCB to inspect Init/Std/Lean.") .caption ]
        else filtered.toList.take 80 |>.map fun tp =>
          let det := if tp.detail.isEmpty then "" else s!" — {tp.detail}"
          .button s!"[{tp.category}] {tp.name} ({tp.scope}){det}" .plain (some (.openDecl tp.name))
      let summaryBadge :=
        if projCounts.total == 0 && depCounts.total == 0 then "CLEAN (0 project/dep)"
        else s!"{projCounts.total} project · {depCounts.total} dependency"
      .screen "Trust Points" none
        [ .list
          [ .section "Inventory Summary"
              s!"Runtime TCB (Init/Std/Lean): {tcbCounts.total} reachable"
              [ .labeled "Status" summaryBadge
              , .labeled "Extern" (toString activeCounts.externCount)
              , .labeled "Unsafe" (toString activeCounts.unsafeCount)
              , .labeled "Implemented By" (toString activeCounts.implementedByCount)
              , .labeled "Declassify%" (toString activeCounts.declassifyCount)
              , .labeled "Non-std Axioms" (toString activeCounts.axiomCount) ]
          , .section "Filter" s!"Showing {min filtered.size 80} of {filtered.size}"
              [ .input .plain "Search" "Name, module, or detail" m.search Msg.setSearch none
              , .picker "Category" ["All", "Extern", "Unsafe", "Impl By", "Declassify", "Axiom"] m.trustCategoryFilter Msg.setTrustCategory
              , .toggle "Include Runtime TCB (Init/Std/Lean)" m.showRuntimeTcb Msg.setShowRuntimeTcb ]
          , .section s!"Trust Points ({filtered.size})" "" rows ] ]

def view (m : Model) : Html Msg :=
  match m.history, m.snapshot with
  | name :: _, some snap =>
    match findDecl snap name with
    | some d => declView snap d
    | none =>
      let matchingTps := snap.allTrustPoints.filter (·.name == name)
      if !matchingTps.isEmpty then
        trustPointDetailView matchingTps name
      else
        .screen name (some .back)
          [ .list [ .section "Not in Lean index" "" [ .text s!"No Lean declaration named {name} was found in the snapshot." .body ] ] ]
  | _, _ =>
    .tabs
      ["Overview", "Explore", "Axioms", "CRAP", "Trust"]
      ["gauge", "doc.text.magnifyingglass", "exclamationmark.shield", "chart.bar", "lock.shield"]
      m.tab Msg.selectTab
      [ overviewScreen m, exploreScreen m, axiomsScreen m, crapScreen m, trustPointsScreen m ]

private def defaultCachePath : IO String := do
  if let some env := ← IO.getEnv "LEAN_SOURCECHECK_SNAPSHOT" then
    return env
  let home := (← IO.getEnv "HOME").getD "."
  return s!"{home}/.cache/lean-sourcecheck/snapshot.json"

private def loadSnapshotFile (path : String) : IO (Except String Snapshot) := do
  let p : System.FilePath := path
  if !(← p.pathExists) then
    return .error s!"file not found: {path}"
  let raw ← IO.FS.readFile p
  match Json.parse raw with
  | .error e => return .error s!"invalid JSON: {e}"
  | .ok j => return fromJson? j

def perform (c : Cmd) (fx : Effects Host) : IO Unit := do
  match c with
  | .loadSnapshot path =>
    let res ← loadSnapshotFile path
    fx.post (.loaded path res)
  | .scanProject dir =>
    let cachePath ← defaultCachePath
    let cli := (← IO.getEnv "LEAN_SOURCECHECK_BIN").getD "lean-sourcecheck"
    let out ← IO.Process.output { cmd := cli, args := #["snapshot", dir, "--out", cachePath] }
    if out.exitCode != 0 then
      fx.post (.loaded cachePath (.error s!"{cli} exited {out.exitCode}: {out.stderr.trimAscii.toString.take 200}"))
    else
      let res ← loadSnapshotFile cachePath
      fx.post (.loaded cachePath res)

def app : Native.App Model Msg Cmd Host :=
  { init := {}, update, view, cmds, host := Msg.host, perform }

initialize Native.register app

end SourceCheckApp
