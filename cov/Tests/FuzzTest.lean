import LeanCov.Fuzz

/-! # End-to-end fuzz supervisor test executable (`leancov-fuzz-test`)

Exercises `LeanCov.Fuzz.main` (parent supervisor, child `LEAN_ABORT_ON_PANIC=1`, corpus replay,
`--target`, `--seed`, `--iterations`, `--max-input`, `--save`, and intentional finding detection). -/

private def cleanTarget : LeanCov.Fuzz.Target := {
  name := "clean"
  seeds := #["hello".toUTF8, "123".toUTF8]
  tokens := #["!".toUTF8, " ".toUTF8]
  check := fun _ input => do
    LeanCov.Fuzz.require (input.size ≤ 65536) "size bound"
    let (b0, p1) := LeanCov.Fuzz.ChoiceSource.u8 input 0
    let (c, p2) := LeanCov.Fuzz.ChoiceSource.coin input p1
    let (_, p3) := LeanCov.Fuzz.ChoiceSource.u16 input p2
    let (_, p4) := LeanCov.Fuzz.ChoiceSource.u32 input p3
    let (_, p5) := LeanCov.Fuzz.ChoiceSource.u64 input p4
    let (mid, p6) := LeanCov.Fuzz.ChoiceSource.between input p5 10 20
    let (idx, p7) := LeanCov.Fuzz.ChoiceSource.pick input p6 7
    let (sp, p8) := LeanCov.Fuzz.ChoiceSource.span input p7 16
    LeanCov.Fuzz.require (mid ≥ 10 && mid ≤ 20) "between bounds"
    LeanCov.Fuzz.require (idx < 7) "pick bounds"
    LeanCov.Fuzz.require (sp.len ≤ 16 && p8 ≤ input.usize) "span bounds"
    let _ := (b0, c)
    return !input.isEmpty
}

private def verifyChoiceSourceDeterminism : IO Unit := do
  let sample : ByteArray := ByteArray.mk #[
    0x42, 0x01, 0x34, 0x12,
    0x78, 0x56, 0x34, 0x12,
    0xEF, 0xCD, 0xAB, 0x90, 0x78, 0x56, 0x34, 0x12,
    0x05, 0x00, 0x00, 0x00,
    0x09, 0x00
  ]
  let (x8, p1) := LeanCov.Fuzz.ChoiceSource.u8 sample 0
  LeanCov.Fuzz.require (x8 == 0x42 && p1 == 1) "ChoiceSource.u8"
  let (bit, p2) := LeanCov.Fuzz.ChoiceSource.coin sample p1
  LeanCov.Fuzz.require (bit == true && p2 == 2) "ChoiceSource.coin"
  let (x16, p3) := LeanCov.Fuzz.ChoiceSource.u16 sample p2
  LeanCov.Fuzz.require (x16 == 0x1234 && p3 == 4) "ChoiceSource.u16"
  let (x32, p4) := LeanCov.Fuzz.ChoiceSource.u32 sample p3
  LeanCov.Fuzz.require (x32 == 0x12345678 && p4 == 8) "ChoiceSource.u32"
  let (x64, p5) := LeanCov.Fuzz.ChoiceSource.u64 sample p4
  LeanCov.Fuzz.require (x64 == 0x1234567890ABCDEF && p5 == 16) "ChoiceSource.u64"
  let (bw, p6) := LeanCov.Fuzz.ChoiceSource.between sample p5 100 110
  LeanCov.Fuzz.require (bw == 105 && p6 == 20) "ChoiceSource.between"
  let (pk, p7) := LeanCov.Fuzz.ChoiceSource.pick sample p6 4
  LeanCov.Fuzz.require (pk == 1 && p7 == 22) "ChoiceSource.pick"
  -- Out-of-bounds reads clamp to 0 without advancing cursor
  let (oob, p8) := LeanCov.Fuzz.ChoiceSource.u64 sample p7
  LeanCov.Fuzz.require (oob == 0 && p8 == 22 && !LeanCov.Fuzz.ChoiceSource.more sample p8) "ChoiceSource OOB"

private def findingTarget : LeanCov.Fuzz.Target := {
  name := "finding"
  seeds := #["ok".toUTF8]
  check := fun _ input => do
    if input.size > 3 then throw (IO.userError "intentional finding")
    return true
}

private def noSeedTarget : LeanCov.Fuzz.Target := {
  name := "noseed"
  seeds := #["ignored".toUTF8]
  check := fun _ _ => return false
}

private def guidedTarget : LeanCov.Fuzz.Target := {
  name := "guided"
  seeds := #["ab".toUTF8]
  tokens := #["!".toUTF8, "x".toUTF8]
  check := fun _ input => do
    if input.size ≥ 2 && input[0]! == 'a'.toUInt8 && input[1]! == 'b'.toUInt8 then
      if input.size ≥ 3 && input[2]! == '!'.toUInt8 then
        let hit := LeanCov.hit 700 fun () => (1 : Nat)
        if input.size ≥ 4 && input[3]! == 'x'.toUInt8 then
          let hit2 := LeanCov.hit 701 fun () => hit + 1
          return hit2 > 0
        return hit > 0
      return true
    return false
}

def main (args : List String) : IO UInt32 := do
  verifyChoiceSourceDeterminism
  let corpus? := (← IO.getEnv "LEANCOV_TEST_CORPUS").map System.FilePath.mk
  LeanCov.Fuzz.main #[cleanTarget, findingTarget, noSeedTarget, guidedTarget] args (corpus := corpus?)
