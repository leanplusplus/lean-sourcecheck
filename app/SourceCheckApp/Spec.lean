import LeanNative.Spec
import LeanNative.Proofs.Spec
import SourceCheckApp.App

/-! # SourceCheckApp.Spec

Formal UI invariants proved for `SourceCheckApp.app`:
1. `tab` is always in `0..4`, `kindFilter` is always in `0..4`, and `trustCategoryFilter` is always in `0..5`.
2. `Snapshot.auditClean` is `true` if and only if an index is present with zero `sorry`
   declarations and zero declarations resting on non-standard axioms. -/

namespace SourceCheckApp
open LeanNative SourceCheck

def Inv (m : Model) : Prop :=
  m.tab < 5 ∧ m.kindFilter < 5 ∧ m.trustCategoryFilter < 6

private theorem clampTab_lt_five (t : Nat) : clampTab t < 5 := by
  unfold clampTab
  split <;> omega

private theorem clampKind_lt_five (k : Nat) : clampKind k < 5 := by
  unfold clampKind
  split <;> omega

private theorem clampTrustCategory_lt_six (c : Nat) : clampTrustCategory c < 6 := by
  unfold clampTrustCategory
  split <;> omega

theorem init_inv : Inv app.init := by
  simp [Inv, app]

theorem update_inv (msg : Msg) (m : Model) (h : Inv m) : Inv (app.update msg m) := by
  cases msg with
  | selectTab t =>
    exact ⟨clampTab_lt_five t, h.2.1, h.2.2⟩
  | setKindFilter k =>
    exact ⟨h.1, clampKind_lt_five k, h.2.2⟩
  | setTrustCategory c =>
    exact ⟨h.1, h.2.1, clampTrustCategory_lt_six c⟩
  | scanProject =>
    dsimp [app, update]
    split <;> exact h
  | host hst =>
    cases hst with
    | loaded p r =>
      cases r <;> exact h
  | _ => exact h

def spec : Spec app.toApp where
  Inv := Inv
  Target := fun _ _ => True
  init_inv := init_inv
  update_inv := update_inv
  view_sat := fun m _ => Html.Sat.of_forall (fun _ => trivial) (app.view m)

theorem auditClean_iff_no_sorry_no_nonstd (s : Snapshot) :
    s.auditClean = true ↔
      ∃ idx, s.index = some idx ∧ idx.sorries.isEmpty = true ∧ idx.nonStandardAxiomDecls.isEmpty = true := by
  cases h : s.index with
  | none =>
    simp [Snapshot.auditClean, h]
  | some idx =>
    simp [Snapshot.auditClean, IndexSnapshot.isClean, h]

end SourceCheckApp
