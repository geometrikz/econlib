/-
# Frozen statements: behavioral round 35

Headline statements of `Behavioral/CPERiskAttitudes.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-35.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.CPERiskAttitudes

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXV

section CPERiskAttitudes
open Econ.ReferenceDependence Finset


theorem frozen_cpe_value {η lam L H : ℝ} (hHL : L ≤ H) (p : ℝ) :
    cpeV η lam L H p = L + p * (H - L) - η * (lam - 1) * p * (1 - p) * (H - L) := by
  first
  | exact @Econ.ReferenceDependence.cpe_value ..
  | (apply @Econ.ReferenceDependence.cpe_value <;> assumption)

theorem frozen_cpe_sure {η lam L H : ℝ} (hHL : L ≤ H) : cpeV η lam L H 0 = L := by
  first
  | exact @Econ.ReferenceDependence.cpe_sure ..
  | (apply @Econ.ReferenceDependence.cpe_sure <;> assumption)

theorem frozen_cpe_rejects_scaled {η lam g ℓ : ℝ} (hg : 0 ≤ g) (hℓ : 0 ≤ ℓ)
    (h : g - ℓ < η * (lam - 1) * (g + ℓ) / 2) (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cpeV η lam (w - ε * ℓ) (w + ε * g) (1 / 2) < cpeV η lam w w 0 := by
  first
  | exact @Econ.ReferenceDependence.cpe_rejects_scaled ..
  | (apply @Econ.ReferenceDependence.cpe_rejects_scaled <;> assumption)

theorem frozen_cpe_accepts_of_eta_zero {lam g ℓ : ℝ} (hgℓ : ℓ < g) (hℓ : 0 ≤ ℓ) (w : ℝ) {ε : ℝ}
    (hε : 0 < ε) : cpeV 0 lam w w 0 < cpeV 0 lam (w - ε * ℓ) (w + ε * g) (1 / 2) := by
  first
  | exact @Econ.ReferenceDependence.cpe_accepts_of_eta_zero ..
  | (apply @Econ.ReferenceDependence.cpe_accepts_of_eta_zero <;> assumption)

theorem frozen_cpe_fosd_violation {η lam L H p : ℝ} (hHL : L < H) (hk : 1 < η * (lam - 1))
    (hp0 : 0 < p) (hp : p < 1 - 1 / (η * (lam - 1))) :
    cpeV η lam L H p < cpeV η lam L H 0 := by
  first
  | exact @Econ.ReferenceDependence.cpe_fosd_violation ..
  | (apply @Econ.ReferenceDependence.cpe_fosd_violation <;> assumption)

theorem frozen_cpe_fosd_iff {η lam L H : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hHL : L < H) :
    (∀ p p', 0 ≤ p → p ≤ p' → p' ≤ 1 → cpeV η lam L H p ≤ cpeV η lam L H p') ↔
      η * (lam - 1) ≤ 1 := by
  first
  | exact @Econ.ReferenceDependence.cpe_fosd_iff ..
  | (apply @Econ.ReferenceDependence.cpe_fosd_iff <;> assumption)

theorem frozen_example_violation : cpeV 1 3 0 1 (1 / 4) < cpeV 1 3 0 1 0 := by
  first
  | exact @Econ.ReferenceDependence.example_violation ..
  | (apply @Econ.ReferenceDependence.example_violation <;> assumption)

end CPERiskAttitudes

end Econ.Audit.BehavioralXXXV
