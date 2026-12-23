import SourceCheck.Model

/-! # SourceCheck.Cli

Robot-friendly JSON CLI for `lean-sourcecheck`:
- `sourcecheck snapshot <project-dir> [--out <file>] [--lcov <file>] [--leancov <file>] [--diff <ref>] [--threshold <N>] [--no-index]`
- `sourcecheck summary <snapshot.json> [--json]`
- `sourcecheck query <snapshot.json> [--kind all|theorem|def|axiom|sorry] [--search <q>] [--over-threshold] [--json]`
-/

namespace SourceCheck.Cli
open Lean

def version : String := "0.1.0"

def help : String :=
  "sourcecheck " ++ version ++ " — unified Lean 4 proof/axiom, trust-points, LOC/CRAP, and coverage CLI\n\n" ++
  "usage:\n" ++
  "  sourcecheck snapshot <project-dir> [--out <file>] [--lcov <file>] [--leancov <file>] [--diff <ref>] [--threshold <N>] [--no-index]\n" ++
  "  sourcecheck summary <snapshot.json> [--json]\n" ++
  "  sourcecheck query <snapshot.json> [--kind all|theorem|def|axiom|sorry] [--search <q>] [--over-threshold] [--json]\n" ++
  "  sourcecheck trust-points <snapshot.json> [--category all|extern|unsafe|implemented_by|declassify|axiom] [--project-only] [--search <q>] [--strict] [--json]\n" ++
  "  sourcecheck --version | --help\n"

private def resolveRepoRoot : IO System.FilePath := do
  let exe ← IO.appPath
  let mut dir := exe.parent.getD "."
  for _ in [:6] do
    if ← (dir / "SourceCheck" / "Inspect.lean").pathExists then
      return dir
    match dir.parent with
    | some p => dir := p
    | none => break
  return ← IO.currentDir

private def parseFloat (s : String) : Option Float :=
  match Json.parse s with
  | .ok (.num n) => some n.toFloat
  | _ => none

private def readSnapshotFile (path : String) : IO (Except String Snapshot) := do
  let p : System.FilePath := path
  if !(← p.pathExists) then return .error s!"snapshot not found: {path}"
  let raw ← IO.FS.readFile p
  match Json.parse raw with
  | .error e => return .error s!"invalid JSON in {path}: {e}"
  | .ok j => return fromJson? j

private def containsSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

def filterDecls (s : Snapshot) (kind : String) (search : String) : Array DeclInfo :=
  let decls := (s.index.map (·.declarations)).getD #[]
  let q := search.toLower
  decls.filter fun d =>
    let kindOk :=
      match kind with
      | "all" | "" => true
      | "sorry" => d.hasSorry
      | "nonstd" => !d.nonStandardAxioms.isEmpty
      | k => d.kind == k
    let searchOk := q.isEmpty || containsSub d.name.toLower q || containsSub d.module.toLower q || containsSub d.file.toLower q
    kindOk && searchOk

def filterMetrics (s : Snapshot) (search : String) (overOnly : Bool) : Array FuncMetric :=
  let q := search.toLower
  s.functions.filter fun f =>
    let overOk := !overOnly || f.isOver s.threshold
    let searchOk := q.isEmpty || containsSub f.name.toLower q || containsSub f.file.toLower q
    overOk && searchOk

def filterTrustPoints (s : Snapshot) (category : String) (includeRuntimeTcb : Bool) (search : String) : Array TrustPoint :=
  let pts := s.allTrustPoints
  let q := search.toLower
  pts.filter fun tp =>
    let scopeOk := includeRuntimeTcb || tp.scope != "runtime_tcb"
    let catOk :=
      match category with
      | "all" | "" => true
      | c => tp.category == c
    let searchOk :=
      q.isEmpty || containsSub tp.name.toLower q || containsSub tp.module.toLower q ||
      containsSub tp.file.toLower q || containsSub tp.detail.toLower q
    scopeOk && catOk && searchOk

def summaryJson (s : Snapshot) : Json :=
  let declCount := (s.index.map (·.declarations.size)).getD 0
  let sorryCount := (s.index.map (·.sorries.size)).getD 0
  let nonStdCount := (s.index.map (·.nonStandardAxiomDecls.size)).getD 0
  let axiomCount := (s.index.map (·.projectAxioms.size)).getD 0
  let allTps := s.allTrustPoints
  let projTpCount := (allTps.filter (·.scope == "project")).size
  let depTpCount := (allTps.filter (·.scope == "dependency")).size
  let tcbTpCount := (allTps.filter (·.scope == "runtime_tcb")).size
  Json.mkObj [
    ("project", toJson s.project),
    ("root", toJson s.root),
    ("toolchain", toJson s.toolchain),
    ("auditClean", toJson s.auditClean),
    ("trustPointsClean", toJson s.trustPointsClean),
    ("declarations", toJson declCount),
    ("sorries", toJson sorryCount),
    ("projectAxioms", toJson axiomCount),
    ("nonStandardAxiomDecls", toJson nonStdCount),
    ("trustPointsProject", toJson projTpCount),
    ("trustPointsDependency", toJson depTpCount),
    ("trustPointsRuntimeTcb", toJson tcbTpCount),
    ("totalCodeLines", toJson (s.loc.map (·.totalCode))),
    ("branchCov", toJson (s.cov.map (·.branchCov))),
    ("lineCov", toJson (s.cov.map (·.lineCov))),
    ("functionsScored", toJson s.functions.size),
    ("overThreshold", toJson s.overThreshold),
    ("threshold", toJson s.threshold),
    ("notes", toJson s.notes)
  ]

private structure SnapOpts where
  projectDir : String := "."
  outFile : Option String := none
  lcovFile : Option String := none
  leancovFile : Option String := none
  diffRef : Option String := none
  threshold : Float := 30.0
  noIndex : Bool := false

private partial def parseSnapOpts (args : List String) (o : SnapOpts := {}) : Except String SnapOpts :=
  match args with
  | [] => .ok o
  | "--out" :: v :: tl => parseSnapOpts tl { o with outFile := some v }
  | "--lcov" :: v :: tl => parseSnapOpts tl { o with lcovFile := some v }
  | "--leancov" :: v :: tl => parseSnapOpts tl { o with leancovFile := some v }
  | "--diff" :: v :: tl => parseSnapOpts tl { o with diffRef := some v }
  | "--threshold" :: v :: tl =>
    match parseFloat v with
    | some x => parseSnapOpts tl { o with threshold := x }
    | none => .error s!"invalid --threshold: {v}"
  | "--no-index" :: tl => parseSnapOpts tl { o with noIndex := true }
  | a :: tl =>
    if a.startsWith "--" then .error s!"unknown option: {a}"
    else parseSnapOpts tl { o with projectDir := a }

private def cmdSnapshot (args : List String) : IO UInt32 := do
  let opts ← match parseSnapOpts args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"sourcecheck: {e}"; return 2
  let repoRoot ← resolveRepoRoot
  let projPath := (← IO.FS.realPath opts.projectDir)
  let project := projPath.fileName.getD "project"
  let toolchain ←
    if ← (projPath / "lean-toolchain").pathExists then
      pure (← IO.FS.readFile (projPath / "lean-toolchain")).trimAscii.toString
    else pure ""
  let mut notes : Array String := #[]

  -- 1. Lean index via SourceCheck/Inspect.lean (unless --no-index)
  let mut idx : Option IndexSnapshot := none
  if !opts.noIndex then
    let inspectScript := repoRoot / "SourceCheck" / "Inspect.lean"
    let elanLake := (← IO.getEnv "HOME").map (fun h => System.FilePath.mk h / ".elan" / "bin" / "lake")
    let lakeCmd ← match elanLake with
      | some p => if ← p.pathExists then pure p.toString else pure "lake"
      | none => pure "lake"
    let out ← IO.Process.output {
      cmd := lakeCmd
      args := #["env", "lean", "--run", inspectScript.toString, "index", "--json"]
      cwd := some projPath
      env := #[
        ("ELAN_TOOLCHAIN", none), ("LEAN", none), ("LEAN_PATH", none),
        ("LEAN_SRC_PATH", none), ("LEAN_SYSROOT", none), ("LAKE", none),
        ("DYLD_LIBRARY_PATH", none), ("LD_LIBRARY_PATH", none)
      ]
    }
    if out.exitCode == 0 then
      match Json.parse out.stdout with
      | .ok j =>
        match fromJson? j with
        | .ok parsed => idx := some parsed
        | .error e => notes := notes.push s!"index decode error: {e}"
      | .error e => notes := notes.push s!"index JSON parse error: {e}"
    else
      notes := notes.push s!"inspect failed (exit {out.exitCode}): {out.stderr.trimAscii.toString.take 240}"

  -- 2. LOC & CRAP via bundled clocrap
  let mut clocrapJson : Option Json := none
  let clocrapBin := repoRoot / "crap" / ".lake" / "build" / "bin" / "clocrap"
  if ← clocrapBin.pathExists then
    let mut cargs : Array String := #["--json", "--threshold", toString opts.threshold]
    let lcovChoice := opts.lcovFile.orElse fun _ => none
    if let some lf := lcovChoice then
      cargs := cargs ++ #["--lcov", lf]
    else if ← (projPath / "lcov.info").pathExists then
      cargs := cargs ++ #["--lcov", (projPath / "lcov.info").toString]
    else if ← (projPath / "build" / "leancov" / "lcov.info").pathExists then
      cargs := cargs ++ #["--lcov", (projPath / "build" / "leancov" / "lcov.info").toString]
    if let some dr := opts.diffRef then
      cargs := cargs ++ #["--diff", dr]
    let out ← IO.Process.output {
      cmd := clocrapBin.toString
      args := cargs
      cwd := some projPath
    }
    -- clocrap exits 1 when functions exceed threshold while still emitting valid JSON.
    if out.exitCode == 0 || out.exitCode == 1 then
      match Json.parse out.stdout with
      | .ok j => clocrapJson := some j
      | .error e => notes := notes.push s!"clocrap JSON parse error: {e}"
    else
      notes := notes.push s!"clocrap failed (exit {out.exitCode}): {out.stderr.trimAscii.toString.take 240}"
  else
    notes := notes.push "clocrap binary not built (run `bin/lean-sourcecheck build`)"

  -- 3. LeanCov coverage JSON if passed or auto-discovered
  let mut leancovJson : Option Json := none
  let lcPath :=
    match opts.leancovFile with
    | some p => some (System.FilePath.mk p)
    | none =>
      let auto := projPath / "build" / "leancov" / "coverage.json"
      some auto
  if let some lp := lcPath then
    if ← lp.pathExists then
      let raw ← IO.FS.readFile lp
      match Json.parse raw with
      | .ok j => leancovJson := some j
      | .error e => notes := notes.push s!"leancov JSON parse error: {e}"
    else if opts.leancovFile.isSome then
      notes := notes.push s!"leancov file not found: {lp}"

  let snap := mergeSnapshot project projPath.toString toolchain opts.threshold idx clocrapJson leancovJson notes
  let encoded := (toJson snap).pretty ++ "\n"
  match opts.outFile with
  | some outPath =>
    let op : System.FilePath := outPath
    if let some parent := op.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile op encoded
    IO.println (summaryJson snap).pretty
  | none =>
    IO.print encoded
  return 0

private def cmdSummary (args : List String) : IO UInt32 := do
  let asJson := args.contains "--json"
  let file := args.filter (!·.startsWith "--") |>.head?
  let some path := file | IO.eprintln "sourcecheck summary: missing <snapshot.json>"; return 2
  match ← readSnapshotFile path with
  | .error e => IO.eprintln s!"sourcecheck: {e}"; return 1
  | .ok s =>
    if asJson then
      IO.println (summaryJson s).pretty
    else
      let clean := if s.auditClean then "CLEAN" else "ATTENTION"
      let decls := (s.index.map (·.declarations.size)).getD 0
      let sorries := (s.index.map (·.sorries.size)).getD 0
      let nonStd := (s.index.map (·.nonStandardAxiomDecls.size)).getD 0
      let loc := s.loc.map (fun l => s!"{l.totalCode} LOC") |>.getD "no LOC"
      let cov := s.cov.map (fun c => s!"branch {fmtPct c.branchCov}, line {fmtPct c.lineCov}") |>.getD "no coverage"
      IO.println s!"{s.project} [{clean}] — {decls} decls, {sorries} sorry, {nonStd} non-std axioms | {loc} | {cov} | {s.overThreshold}/{s.functions.size} over CRAP {fmtScore s.threshold}"
    return 0

private partial def parseQuery (args : List String) (file : Option String := none) (kind := "all")
    (search := "") (over := false) (asJson := false) : (Option String × String × String × Bool × Bool) :=
  match args with
  | [] => (file, kind, search, over, asJson)
  | "--kind" :: v :: tl => parseQuery tl file v search over asJson
  | "--search" :: v :: tl => parseQuery tl file kind v over asJson
  | "--over-threshold" :: tl => parseQuery tl file kind search true asJson
  | "--json" :: tl => parseQuery tl file kind search over true
  | a :: tl =>
    if a.startsWith "--" then parseQuery tl file kind search over asJson
    else parseQuery tl (file.orElse fun _ => some a) kind search over asJson

private def cmdQuery (args : List String) : IO UInt32 := do
  let (file, kind, search, overOnly, asJson) := parseQuery args
  let some path := file | IO.eprintln "sourcecheck query: missing <snapshot.json>"; return 2
  match ← readSnapshotFile path with
  | .error e => IO.eprintln s!"sourcecheck: {e}"; return 1
  | .ok s =>
    let decls := filterDecls s kind search
    let funcs := filterMetrics s search overOnly
    if asJson then
      IO.println (Json.mkObj [
        ("declarations", toJson decls),
        ("functions", toJson funcs)
      ]).pretty
    else
      IO.println s!"Declarations ({decls.size}):"
      for d in decls.take 25 do
        IO.println s!"  {d.kind} {d.name} ({d.file}:{d.line})"
      IO.println s!"Functions ({funcs.size}):"
      for f in funcs.take 25 do
        let cs := f.rankCrap.map fmtScore |>.getD "-"
        IO.println s!"  CRAP={cs} CC={f.cc} {f.name} ({f.file}:{f.line})"
    return 0

private structure TrustOpts where
  file : Option String := none
  category : String := "all"
  search : String := ""
  projectOnly : Bool := false
  strict : Bool := false
  asJson : Bool := false

private partial def parseTrustOpts (args : List String) (o : TrustOpts := {}) : TrustOpts :=
  match args with
  | [] => o
  | "--category" :: v :: tl => parseTrustOpts tl { o with category := v }
  | "--search" :: v :: tl => parseTrustOpts tl { o with search := v }
  | "--project-only" :: tl => parseTrustOpts tl { o with projectOnly := true }
  | "--strict" :: tl => parseTrustOpts tl { o with strict := true }
  | "--json" :: tl => parseTrustOpts tl { o with asJson := true }
  | a :: tl =>
    if a.startsWith "--" then parseTrustOpts tl o
    else parseTrustOpts tl { o with file := o.file.orElse fun _ => some a }

private def cmdTrustPoints (args : List String) : IO UInt32 := do
  let opts := parseTrustOpts args
  let some path := opts.file | IO.eprintln "sourcecheck trust-points: missing <snapshot.json>"; return 2
  match ← readSnapshotFile path with
  | .error e => IO.eprintln s!"sourcecheck: {e}"; return 1
  | .ok s =>
    let filteredAll := filterTrustPoints s opts.category true opts.search
    let rep := buildTrustPointsReport s.project s.root s.toolchain none (!opts.projectOnly) filteredAll
    if opts.asJson then
      IO.println (toJson rep).pretty
    else
      let label := if rep.clean then "CLEAN" else "TRUST_POINTS_FOUND"
      IO.println s!"trust-points ({s.project}): {rep.projectCounts.total} project, {rep.dependencyCounts.total} dependency, {rep.runtimeTcbCounts.total} runtime_tcb [{label}]"
      for tp in rep.trustPoints do
        let loc := if tp.line > 0 then s!" ({tp.file}:{tp.line})" else if !tp.module.isEmpty then s!" ({tp.module})" else ""
        IO.println s!"  [{tp.scope}] {tp.category} {tp.name}{loc} — {tp.detail}"
    return if opts.strict && !rep.clean then 1 else 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] => IO.print help; return 0
  | ["--version"] => IO.println s!"sourcecheck {version}"; return 0
  | "snapshot" :: rest => cmdSnapshot rest
  | "summary" :: rest => cmdSummary rest
  | "query" :: rest => cmdQuery rest
  | "trust-points" :: rest => cmdTrustPoints rest
  | _ => IO.eprintln help; return 2

end SourceCheck.Cli
