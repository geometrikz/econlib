/-
# Frozen statements: behavioral round 37

Headline statements of `Behavioral/CPEGeneral.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-37.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.CPEGeneral

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXVII

section CPEGeneral
open Econ.ReferenceDependence Finset
variable {ι : Type*} [Fintype ι]

theorem frozen_cpeU_eq (η lam : ℝ) (x : ι → ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    cpeU η lam x p = ∑ i, p i * x i -
      η * (lam - 1) / 2 * ∑ i, ∑ j, p i * p j * |x i - x j| := by
  first
  | exact @Econ.ReferenceDependence.cpeU_eq ..
  | (apply @Econ.ReferenceDependence.cpeU_eq <;> assumption)

theorem frozen_cpeU_const (η lam c : ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    cpeU η lam (fun _ => c) p = c := by
  first
  | exact @Econ.ReferenceDependence.cpeU_const ..
  | (apply @Econ.ReferenceDependence.cpeU_const <;> assumption)

theorem frozen_cpeU_le_mean {η lam : ℝ} (hk : 0 ≤ η * (lam - 1)) (x : ι → ℝ) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    cpeU η lam x p ≤ cpeU η lam (fun _ => ∑ i, p i * x i) p := by
  first
  | exact @Econ.ReferenceDependence.cpeU_le_mean ..
  | (apply @Econ.ReferenceDependence.cpeU_le_mean <;> assumption)

theorem frozen_cpeU_mono {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hk : η * (lam - 1) ≤ 1)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) {x x' : ι → ℝ}
    (hxx : x ≤ x') :
    cpeU η lam x p ≤ cpeU η lam x' p := by
  first
  | exact @Econ.ReferenceDependence.cpeU_mono ..
  | (apply @Econ.ReferenceDependence.cpeU_mono <;> assumption)

theorem frozen_cpeV_eq_cpeU (η lam L H q : ℝ) : cpeV η lam L H q = cpeU η lam ![L, H] (lot q) := by
  first
  | exact @Econ.ReferenceDependence.cpeV_eq_cpeU ..
  | (apply @Econ.ReferenceDependence.cpeV_eq_cpeU <;> assumption)

theorem frozen_cpeU_mono_iff {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) :
    (∀ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ x x' : Fin 2 → ℝ, x ≤ x' → cpeU η lam x p ≤ cpeU η lam x' p) ↔
      η * (lam - 1) ≤ 1 := by
  first
  | exact @Econ.ReferenceDependence.cpeU_mono_iff ..
  | (apply @Econ.ReferenceDependence.cpeU_mono_iff <;> assumption)

end CPEGeneral

end Econ.Audit.BehavioralXXXVII
