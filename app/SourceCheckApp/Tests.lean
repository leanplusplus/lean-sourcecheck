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
        topLevel := #["Sample.Core.main_thm"] }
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
  ok := (← check "tab clamped < 4" (m2.tab == 0)) && ok
  let m3 := app.update (.setKindFilter 99) m2
  ok := (← check "kind clamped < 5" (m3.kindFilter == 0)) && ok
  let m4 := app.update (.openDecl "Sample.Core.main_thm") m3
  ok := (← check "openDecl pushes history" (m4.history == ["Sample.Core.main_thm"])) && ok
  let m5 := app.update .back m4
  ok := (← check "back pops history" m5.history.isEmpty) && ok
  let s0 := Session.start app.toApp
  ok := (← check "Session.start renders" (!s0.lastView.children.isEmpty)) && ok
  return if ok then 0 else 1
