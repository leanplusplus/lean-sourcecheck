import SourceCheckApp

open SourceCheckApp SourceCheck LeanNative

private def fixture : Snapshot :=
  { project := "sample"
    root := "/tmp/sample"
    toolchain := "leanprover/lean4:v4.35.0"
    threshold := 30.0
    index := some
      { project := "sample"
        root := "/tmp/sample"
        toolchain := "leanprover/lean4:v4.35.0"
        modules := #["Sample.Core"]
        declarations := #[
          { name := "Sample.Core.main_thm", kind := "theorem", module := "Sample.Core", file := "Sample/Core.lean", line := 10, endLine := 18, statement := "Nat → Nat", deps := #["Sample.Core.helper"] },
          { name := "Sample.Core.helper", kind := "def", module := "Sample.Core", file := "Sample/Core.lean", line := 1, endLine := 8, statement := "Nat → Nat", usedBy := #["Sample.Core.main_thm"] }
        ]
        topLevel := #["Sample.Core.main_thm"]
        trustPoints := #[
          { name := "Sample.Core.ffiFn", category := "extern", scope := "project", module := "Sample.Core", file := "Sample/Core.lean", line := 22, detail := "c_ffi_fn", via := #["Sample.Core.helper", "Sample.Core.ffiFn"] },
          { name := "Sample.Core.declassOut", category := "declassify", scope := "project", module := "Sample.Core", file := "Sample/Core.lean", line := 30, detail := "reason: pub-hash", via := #["Sample.Core.declassOut"] },
          { name := "Nat.add", category := "extern", scope := "runtime_tcb", module := "Init.Prelude", file := "Init/Prelude.lean", line := 100, detail := "lean_nat_add", via := #["Sample.Core.helper", "Nat.add"] }
        ] }
    loc := some { totalFiles := 1, totalBlank := 2, totalComment := 3, totalCode := 18, languages := #[{ language := "Lean", files := 1, blank := 2, comment := 3, code := 18 }] }
    functions := #[{ name := "Sample.Core.helper", file := "Sample/Core.lean", line := 1, endLine := 8, cc := 4, coverage := some 0.5, crap := some 5.0, source := "clocrap" }] }

private def check (name : String) (ok : Bool) : IO Bool := do
  if ok then IO.println s!"ok   {name}"; return true
  else IO.eprintln s!"FAIL {name}"; return false

def main : IO UInt32 := do
  let mut ok := true
  let m0 := app.init
  let m1 := app.update (.host (.loaded "/tmp/snap.json" (.ok fixture))) m0
  ok := (← check "loaded snapshot" (m1.snapshot.isSome && m1.status == "Loaded sample")) && ok
  let m2 := app.update (.selectTab 99) m1
  ok := (← check "tab clamped < 5" (m2.tab == 0)) && ok
  let mTab4 := app.update (.selectTab 4) m1
  ok := (← check "trust tab selectable (tab=4)" (mTab4.tab == 4)) && ok
  let m3 := app.update (.setKindFilter 99) m2
  ok := (← check "kind clamped < 5" (m3.kindFilter == 0)) && ok
  let mTcBad := app.update (.setTrustCategory 99) mTab4
  ok := (← check "trust category clamped < 6" (mTcBad.trustCategoryFilter == 0)) && ok
  let mTcDeclass := app.update (.setTrustCategory 4) mTab4
  ok := (← check "trust category declassify selectable" (mTcDeclass.trustCategoryFilter == 4)) && ok
  let mTcb := app.update (.setShowRuntimeTcb true) mTcDeclass
  ok := (← check "showRuntimeTcb toggleable" mTcb.showRuntimeTcb) && ok
  let m4 := app.update (.openDecl "Sample.Core.main_thm") m3
  ok := (← check "openDecl pushes history" (m4.history == ["Sample.Core.main_thm"])) && ok
  let m5 := app.update .back m4
  ok := (← check "back pops history" m5.history.isEmpty) && ok
  let mTpDetail := app.update (.openDecl "Nat.add") mTab4
  ok := (← check "openDecl trust-point renders detail view" (!(app.view mTpDetail).children.isEmpty)) && ok
  ok := (← check "trust tab view renders" (!(app.view mTab4).children.isEmpty)) && ok
  let s0 := Session.start app.toApp
  ok := (← check "Session.start renders" (!s0.lastView.children.isEmpty)) && ok
  return if ok then 0 else 1
