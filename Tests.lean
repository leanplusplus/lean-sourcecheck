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
  return if ok then 0 else 1
