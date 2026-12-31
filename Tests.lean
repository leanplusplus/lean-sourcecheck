import SourceCheck

open SourceCheck Lean

private def sampleClocrap : String := "{
  \"languages\": [
    {\"language\": \"Lean\", \"files\": 2, \"blank\": 10, \"comment\": 5, \"code\": 120},
    {\"language\": \"C\", \"files\": 1, \"blank\": 2, \"comment\": 1, \"code\": 40}
  ],
  \"total\": {\"files\": 3, \"blank\": 12, \"comment\": 6, \"code\": 160},
  \"functions\": {
    \"threshold\": 30.0,
    \"over_threshold\": 1,
    \"functions\": [
      {\"path\": \"Foo/Bar.lean\", \"name\": \"Foo.Bar.parse\", \"line\": 10, \"end_line\": 30, \"complexity\": 8, \"coverage\": 0.25, \"crap\": 35.0, \"unused\": false},
      {\"path\": \"src/util.c\", \"name\": \"helper\", \"line\": 4, \"end_line\": 9, \"complexity\": 2, \"coverage\": 1.0, \"crap\": 2.0, \"unused\": true}
    ]
  }
}"

private def sampleLeancov : String := "{
  \"sitesTotal\": 40,
  \"sitesHit\": 30,
  \"branchCov\": 0.75,
  \"linesTotal\": 100,
  \"linesHit\": 80,
  \"lineCov\": 0.80,
  \"functionsTotal\": 2,
  \"functionsHit\": 2,
  \"maxCrap\": 32.5,
  \"maxCogCrap\": 41.0,
  \"avgCrap\": 17.0,
  \"avgCogCrap\": 21.0,
  \"crapOver30\": 1,
  \"cogCrapOver30\": 1,
  \"functions\": [
    {\"name\": \"Foo.Bar.parse\", \"file\": \"./Foo/Bar.lean\", \"line\": 10, \"endLine\": 30, \"cc\": 8, \"cognitive\": 11, \"branchCov\": 0.5, \"crap\": 32.5, \"cogCrap\": 41.0, \"uncoveredLines\": [14, 20]},
    {\"name\": \"Foo.Bar.ok\", \"file\": \"Foo/Bar.lean\", \"line\": 32, \"endLine\": 40, \"cc\": 1, \"cognitive\": 0, \"branchCov\": 1.0, \"crap\": 1.0, \"cogCrap\": 0.0, \"uncoveredLines\": []}
  ]
}"

private def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"ok   {name}"
    return true
  else
    IO.eprintln s!"FAIL {name}"
    return false

def main : IO UInt32 := do
  let cj := (Json.parse sampleClocrap).toOption.get!
  let lj := (Json.parse sampleLeancov).toOption.get!
  let idxClean : IndexSnapshot :=
    { project := "demo", root := "/tmp/demo", toolchain := "v4.35.0"
      modules := #["Foo.Bar"]
      declarations := #[
        { name := "Foo.Bar.parse", kind := "def", module := "Foo.Bar", file := "Foo/Bar.lean", line := 10, endLine := 30, statement := "String → Nat" },
        { name := "Foo.Bar.sound", kind := "theorem", module := "Foo.Bar", file := "Foo/Bar.lean", line := 42, endLine := 50, statement := "True", axioms := #["propext"] }
      ]
      topLevel := #["Foo.Bar.sound"] }
  let snap := mergeSnapshot "demo" "/tmp/demo" "v4.35.0" 30.0 (some idxClean) (some cj) (some lj)
  let mut ok := true
  ok := (← check "loc parsed" (snap.loc.map (·.totalCode) == some 160)) && ok
  ok := (← check "cov parsed" (snap.cov.map (·.sitesHit) == some 30)) && ok
  ok := (← check "merged count" (snap.functions.size == 3)) && ok
  ok := (← check "merged top function" (snap.functions[0]!.name == "Foo.Bar.parse" && snap.functions[0]!.source == "both")) && ok
  ok := (← check "over threshold" (snap.overThreshold == 1)) && ok
  ok := (← check "audit clean true" snap.auditClean) && ok
  let m1 := snap.findMetricForDecl idxClean.declarations[0]!
  ok := (← check "findMetricForDecl exact" (m1.map (·.cognitive) == some (some 11))) && ok
  let dirtyIdx := { idxClean with sorries := #["Foo.Bar.sound"] }
  let dirtySnap := { snap with index := some dirtyIdx }
  ok := (← check "audit clean false on sorry" (!dirtySnap.auditClean)) && ok
  ok := (← check "query theorem filter" ((Cli.filterDecls snap "theorem" "").size == 1)) && ok
  ok := (← check "query over-threshold" ((Cli.filterMetrics snap "" true).size == 1)) && ok
  -- Roundtrip JSON serialization
  let rt : Except String Snapshot := fromJson? (toJson snap)
  ok := (← check "Snapshot JSON roundtrip" rt.isOk) && ok

  -- Backwards-compatible IndexSnapshot JSON (missing `trustPoints` defaults to #[])
  let legacyIdxJson := Json.mkObj [
    ("project", toJson "legacy"),
    ("root", toJson ".lake/build/legacy"),
    ("modules", toJson (#["Legacy"] : Array String)),
    ("declarations", toJson (#[] : Array DeclInfo))
  ]
  let legacyParsed : Except String IndexSnapshot := fromJson? legacyIdxJson
  ok := (← check "legacy IndexSnapshot without trustPoints parses" (legacyParsed.toOption.map (·.trustPoints.isEmpty) == some true)) && ok

  -- Model & Cli trust-point helpers
  let sampleTps : Array TrustPoint := #[
    { name := "Pkg.myExtern", category := "extern", scope := "project", module := "Pkg", file := "Pkg.lean", line := 5, detail := "my_c_fn" },
    { name := "Pkg.myUnsafe", category := "unsafe", scope := "project", module := "Pkg", file := "Pkg.lean", line := 8, detail := "unsafe def" },
    { name := "Pkg.myImpl", category := "implemented_by", scope := "project", module := "Pkg", file := "Pkg.lean", line := 11, detail := "implemented_by Pkg.myUnsafe" },
    { name := "Pkg.myDeclass", category := "declassify", scope := "project", module := "Pkg", file := "Pkg.lean", line := 15, detail := "reason: audit" },
    { name := "Pkg.myAxiom", category := "axiom", scope := "project", module := "Pkg", file := "Pkg.lean", line := 19, detail := "non-standard axiom" },
    { name := "Nat.add", category := "extern", scope := "runtime_tcb", module := "Init.Prelude", file := "Init/Prelude.lean", line := 100, detail := "lean_nat_add" }
  ]
  let tpIdx := { idxClean with trustPoints := sampleTps }
  let tpSnap := { snap with index := some tpIdx }
  ok := (← check "trustPointsClean false when project has trust points" (!tpSnap.trustPointsClean)) && ok
  ok := (← check "trustPointsClean true when only runtime_tcb"
    ({ snap with index := some { idxClean with trustPoints := #[sampleTps[5]!] } }).trustPointsClean) && ok
  ok := (← check "filterTrustPoints excludes runtime_tcb by default"
    ((Cli.filterTrustPoints tpSnap "all" false "").size == 5)) && ok
  ok := (← check "filterTrustPoints includes runtime_tcb when requested"
    ((Cli.filterTrustPoints tpSnap "all" true "").size == 6)) && ok
  ok := (← check "filterTrustPoints category=declassify"
    ((Cli.filterTrustPoints tpSnap "declassify" true "").size == 1)) && ok
  ok := (← check "filterTrustPoints search detail"
    ((Cli.filterTrustPoints tpSnap "all" true "my_c_fn").size == 1)) && ok
  let rep := buildTrustPointsReport "demo" ".lake/build/demo" "v4.35.0" none true sampleTps
  ok := (← check "TrustPointsReport counts"
    (!rep.clean && rep.projectCounts.total == 5 && rep.projectCounts.externCount == 1 &&
     rep.projectCounts.unsafeCount == 1 && rep.projectCounts.implementedByCount == 1 &&
     rep.projectCounts.declassifyCount == 1 && rep.projectCounts.axiomCount == 1 &&
     rep.runtimeTcbCounts.total == 1)) && ok
  let repRt : Except String TrustPointsReport := fromJson? (toJson rep)
  ok := (← check "TrustPointsReport JSON roundtrip" repRt.isOk) && ok

  -- End-to-end negative controls for all 5 trust-point categories via SourceCheck/Inspect.lean
  let repoRoot ← IO.currentDir
  let inspectScript := repoRoot / "SourceCheck" / "Inspect.lean"
  let selfTc := (← IO.FS.readFile (repoRoot / "lean-toolchain")).trimAscii.toString
  let tcList ← IO.Process.output { cmd := "elan", args := #["toolchain", "list"] }
  let lnppTc :=
    if selfTc.startsWith "leanplusplus/lean4:" then selfTc
    else if tcList.exitCode == 0 && (tcList.stdout.splitOn "leanplusplus/lean4:v4.38.0-lnpp.4").length > 1 then
      "leanplusplus/lean4:v4.38.0-lnpp.4"
    else
      "leanplusplus/lean4:v4.38.0-lnpp.3"
  let hasLnpp :=
    selfTc.startsWith "leanplusplus/lean4:" ||
    (tcList.exitCode == 0 && (tcList.stdout.splitOn lnppTc).length > 1)
  let testDir : System.FilePath := repoRoot / ".lake" / "build" / "tmp_trust_points_negctrl"
  let _ ← IO.Process.output { cmd := "rm", args := #["-rf", testDir.toString] }
  IO.FS.createDirAll (testDir / "NegCtrl")
  let tcContent ← if hasLnpp then pure (lnppTc ++ "\n") else IO.FS.readFile (repoRoot / "lean-toolchain")
  IO.FS.writeFile (testDir / "lean-toolchain") tcContent
  IO.FS.writeFile (testDir / "lakefile.toml")
    "name = \"negctrl\"\ndefaultTargets = [\"NegCtrl\"]\n\n[[lean_lib]]\nname = \"NegCtrl\"\n"
  let secretBlock :=
    if hasLnpp then
      "
@[secret]
structure SecretKey where
  v : UInt64

def entryDeclassify (k : @& SecretKey) : UInt64 :=
  declassify% \"neg-audit-reason\" k.v

partial def entryPartialDeclassify (k : @& SecretKey) (n : Nat) : UInt64 :=
  if n == 0 then declassify% \"neg-partial-reason\" k.v else entryPartialDeclassify k (n - 1)
"
    else ""
  IO.FS.writeFile (testDir / "NegCtrl.lean") (
"namespace NegCtrl

def cleanEntry (x : Nat) : Nat := x + 1

@[extern \"neg_c_helper\"]
opaque negExtern (x : Nat) : Nat

def entryExtern (x : Nat) : Nat := negExtern x

unsafe def negUnsafe (x : Nat) : Nat := x + 1

unsafe def entryUnsafe (x : Nat) : Nat := negUnsafe x

def safeSpec (x : Nat) : Nat := x + 1

@[implemented_by negUnsafe]
def negImplBy (x : Nat) : Nat := safeSpec x

def entryImplBy (x : Nat) : Nat := negImplBy x

axiom negCustomAxiom : True

theorem entryAxiom : True := negCustomAxiom
" ++ secretBlock ++ "
end NegCtrl
")
  let elanLake := (← IO.getEnv "HOME").map (fun h => System.FilePath.mk h / ".elan" / "bin" / "lake")
  let lakeCmd ← match elanLake with
    | some p => if ← p.pathExists then pure p.toString else pure "lake"
    | none => pure "lake"
  let cleanEnv : Array (String × Option String) := #[
    ("LEAN_NUM_THREADS", some "6"),
    ("ELAN_TOOLCHAIN", none),
    ("LEAN", none),
    ("LEAN_PATH", none),
    ("LEAN_SRC_PATH", none),
    ("LEAN_SYSROOT", none),
    ("LAKE", none),
    ("DYLD_LIBRARY_PATH", none),
    ("LD_LIBRARY_PATH", none)
  ]
  let buildOut ← IO.Process.output {
    cmd := lakeCmd
    args := #["build"]
    cwd := some testDir
    env := cleanEnv
  }
  ok := (← check "negctrl fixture builds" (buildOut.exitCode == 0)) && ok
  if buildOut.exitCode == 0 then
    let runInspect (extraArgs : Array String) : IO IO.Process.Output :=
      IO.Process.output {
        cmd := lakeCmd
        args := #["env", "lean", "--run", inspectScript.toString, "trust-points"] ++ extraArgs
        cwd := some testDir
        env := cleanEnv
      }
    let parseReport (out : IO.Process.Output) : Option TrustPointsReport :=
      match Json.parse out.stdout >>= fromJson? with
      | .ok r => some r
      | .error _ => none

    -- 1. Clean entry point has 0 project/dep trust points (strict passes, runtime_tcb still visible when not --project-only)
    let outCleanStrict ← runInspect #["NegCtrl.cleanEntry", "--project-only", "--strict", "--json"]
    let repCleanStrict := parseReport outCleanStrict
    ok := (← check "cleanEntry --project-only --strict exits 0" (outCleanStrict.exitCode == 0)) && ok
    ok := (← check "cleanEntry has 0 project trust points"
      (repCleanStrict.map (fun r => r.clean && r.trustPoints.isEmpty && r.projectCounts.total == 0) == some true)) && ok

    let outCleanFull ← runInspect #["NegCtrl.cleanEntry", "--json"]
    let repCleanFull := parseReport outCleanFull
    ok := (← check "cleanEntry full report includes runtime_tcb (Nat.add)"
      (repCleanFull.map (fun r => r.clean && r.runtimeTcbCounts.externCount > 0 &&
        r.trustPoints.any (fun tp => tp.name == "Nat.add" && tp.scope == "runtime_tcb")) == some true)) && ok

    -- 2. Negative control: extern
    let outExt ← runInspect #["NegCtrl.entryExtern", "--project-only", "--strict", "--json"]
    let repExt := parseReport outExt
    ok := (← check "negctrl extern exits 1 under --strict" (outExt.exitCode == 1)) && ok
    ok := (← check "negctrl extern detected with C symbol detail"
      (repExt.map (fun r => !r.clean && r.projectCounts.externCount == 1 && r.projectCounts.total == 1 &&
        r.trustPoints.any (fun tp => tp.name == "NegCtrl.negExtern" && tp.category == "extern" && tp.detail == "neg_c_helper")) == some true)) && ok

    -- 3. Negative control: unsafe
    let outUns ← runInspect #["NegCtrl.entryUnsafe", "--project-only", "--strict", "--json"]
    let repUns := parseReport outUns
    ok := (← check "negctrl unsafe exits 1 under --strict" (outUns.exitCode == 1)) && ok
    ok := (← check "negctrl unsafe detected"
      (repUns.map (fun r => !r.clean && r.projectCounts.unsafeCount ≥ 2 &&
        r.trustPoints.any (fun tp => tp.name == "NegCtrl.negUnsafe" && tp.category == "unsafe")) == some true)) && ok

    -- 4. Negative control: implemented_by (and transitive unsafe target!)
    let outImpl ← runInspect #["NegCtrl.entryImplBy", "--project-only", "--strict", "--json"]
    let repImpl := parseReport outImpl
    ok := (← check "negctrl implemented_by exits 1 under --strict" (outImpl.exitCode == 1)) && ok
    ok := (← check "negctrl implemented_by + transitive unsafe target detected"
      (repImpl.map (fun r => !r.clean && r.projectCounts.implementedByCount == 1 && r.projectCounts.unsafeCount == 1 &&
        r.trustPoints.any (fun tp => tp.name == "NegCtrl.negImplBy" && tp.category == "implemented_by") &&
        r.trustPoints.any (fun tp => tp.name == "NegCtrl.negUnsafe" && tp.category == "unsafe")) == some true)) && ok

    -- 5. Negative control: custom axiom
    let outAx ← runInspect #["NegCtrl.entryAxiom", "--project-only", "--strict", "--json"]
    let repAx := parseReport outAx
    ok := (← check "negctrl custom axiom exits 1 under --strict" (outAx.exitCode == 1)) && ok
    ok := (← check "negctrl custom axiom detected"
      (repAx.map (fun r => !r.clean && r.projectCounts.axiomCount == 1 &&
        r.trustPoints.any (fun tp => tp.name == "NegCtrl.negCustomAxiom" && tp.category == "axiom" && tp.scope == "project")) == some true)) && ok

    -- 6. Negative control: declassify% (direct + partial _unsafe_rec) on Lean++ toolchain
    if hasLnpp then
      let outDec ← runInspect #["NegCtrl.entryDeclassify", "--project-only", "--strict", "--json"]
      let repDec := parseReport outDec
      ok := (← check "negctrl declassify% exits 1 under --strict" (outDec.exitCode == 1)) && ok
      ok := (← check "negctrl declassify% detected with audit reason"
        (repDec.map (fun r => !r.clean && r.projectCounts.declassifyCount == 1 &&
          r.trustPoints.any (fun tp => tp.name == "NegCtrl.entryDeclassify" && tp.category == "declassify" &&
            (tp.detail.splitOn "neg-audit-reason").length > 1)) == some true)) && ok

      let outPDec ← runInspect #["NegCtrl.entryPartialDeclassify", "--project-only", "--strict", "--json"]
      let repPDec := parseReport outPDec
      ok := (← check "negctrl partial def declassify% attributed to enclosing decl"
        (repPDec.map (fun r => !r.clean && r.projectCounts.declassifyCount == 1 &&
          r.trustPoints.any (fun tp => tp.name == "NegCtrl.entryPartialDeclassify" && tp.category == "declassify" &&
            (tp.detail.splitOn "neg-partial-reason").length > 1)) == some true)) && ok

    -- 7. Whole-package scan discovers all categories at once
    let outPkg ← runInspect #["--json"]
    let repPkg := parseReport outPkg
    let expectedDeclass := if hasLnpp then 2 else 0
    ok := (← check "whole-package trust-points enumerates all categories"
      (repPkg.map (fun r => !r.clean &&
        r.projectCounts.externCount ≥ 1 &&
        r.projectCounts.unsafeCount ≥ 2 &&
        r.projectCounts.implementedByCount ≥ 1 &&
        r.projectCounts.axiomCount ≥ 1 &&
        r.projectCounts.declassifyCount == expectedDeclass &&
        r.runtimeTcbCounts.total > 0) == some true)) && ok

    -- 8. Snapshot CLI + `sourcecheck trust-points <snapshot.json>` roundtrip
    let snapPath := testDir / "negctrl_snap.json"
    let snapExit ← Cli.main ["snapshot", testDir.toString, "--out", snapPath.toString]
    ok := (← check "sourcecheck snapshot captures trustPoints" (snapExit == 0)) && ok
    let tpCliExit ← Cli.main ["trust-points", snapPath.toString, "--project-only", "--strict", "--json"]
    ok := (← check "sourcecheck trust-points <snapshot.json> --strict exits 1 on dirty snapshot" (tpCliExit == 1)) && ok
  else
    IO.eprintln s!"negctrl build stdout:\n{buildOut.stdout}\nnegctrl build stderr:\n{buildOut.stderr}"

  let _ ← IO.Process.output { cmd := "rm", args := #["-rf", testDir.toString] }
  return if ok then 0 else 1
