/-
# Frozen statements: behavioral round 38

Headline statements of `Behavioral/CPEDominance.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-38.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.CPEDominance

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXVIII

section CPEDominance
open Econ.ReferenceDependence Finset
variable {ι : Type*} [Fintype ι]

theorem frozen_integral_ind {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ t in a..b, ind c t = c - a := by
  first
  | exact @Econ.ReferenceDependence.integral_ind ..
  | (apply @Econ.ReferenceDependence.integral_ind <;> assumption)

theorem frozen_layerG_mono {k s s' : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1) (hs : 0 ≤ s) (hss : s ≤ s') :
    layerG k s ≤ layerG k s' := by
  first
  | exact @Econ.ReferenceDependence.layerG_mono ..
  | (apply @Econ.ReferenceDependence.layerG_mono <;> assumption)

theorem frozen_cpeU_eq_integral (η lam : ℝ) {x p : ι → ℝ} (hp : ∑ i, p i = 1) {a b : ℝ}
    (hxa : ∀ i, a ≤ x i) (hxb : ∀ i, x i ≤ b) :
    cpeU η lam x p = a + ∫ t in a..b, layerG (η * (lam - 1)) (survival x p t) := by
  first
  | exact @Econ.ReferenceDependence.cpeU_eq_integral ..
  | (apply @Econ.ReferenceDependence.cpeU_eq_integral <;> assumption)

theorem frozen_cpeU_fosd {κ : Type*} [Fintype κ] {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam)
    (hk : η * (lam - 1) ≤ 1) {x p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    {y q : κ → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (hdom : ∀ t, survival x p t ≤ survival y q t) :
    cpeU η lam x p ≤ cpeU η lam y q := by
  first
  | exact @Econ.ReferenceDependence.cpeU_fosd ..
  | (apply @Econ.ReferenceDependence.cpeU_fosd <;> assumption)

theorem frozen_cpeU_fosd_iff {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) :
    (∀ (n : ℕ) (x p y q : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ t, survival x p t ≤ survival y q t) →
      cpeU η lam x p ≤ cpeU η lam y q) ↔ η * (lam - 1) ≤ 1 := by
  first
  | exact @Econ.ReferenceDependence.cpeU_fosd_iff ..
  | (apply @Econ.ReferenceDependence.cpeU_fosd_iff <;> assumption)

end CPEDominance

end Econ.Audit.BehavioralXXXVIII
