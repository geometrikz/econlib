/-
# Frozen statements: behavioral round 79

Headline statements of `Behavioral/HedonicEditing.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-79.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.HedonicEditing

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXIX

section HedonicEditing
open Econ.HedonicEditing Set


theorem frozen_segregate_gains {v : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : v (x + y) ≤ v x + v y := by
  first
  | exact @Econ.HedonicEditing.segregate_gains ..
  | (apply @Econ.HedonicEditing.segregate_gains <;> assumption)

theorem frozen_integrate_losses {v : ℝ → ℝ} (hc : ConvexOn ℝ (Iic 0) v) (h0 : v 0 = 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : v (-x) + v (-y) ≤ v (-(x + y)) := by
  first
  | exact @Econ.HedonicEditing.integrate_losses ..
  | (apply @Econ.HedonicEditing.integrate_losses <;> assumption)

theorem frozen_integrate_mixed_gain {v : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0)
    (hla : ∀ y, 0 ≤ y → v (-y) ≤ -v y) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    v x + v (-y) ≤ v (x - y) := by
  first
  | exact @Econ.HedonicEditing.integrate_mixed_gain ..
  | (apply @Econ.HedonicEditing.integrate_mixed_gain <;> assumption)

theorem frozen_silver_lining :
    vEx 0 = 0 ∧ StrictMono vEx ∧ ConcaveOn ℝ (Ici 0) vEx ∧ ConvexOn ℝ (Iic 0) vEx ∧
      (∀ y, 0 ≤ y → vEx (-y) ≤ -vEx y) ∧ vEx (1 / 2 - 3) < vEx (1 / 2) + vEx (-3) := by
  first
  | exact @Econ.HedonicEditing.silver_lining ..
  | (apply @Econ.HedonicEditing.silver_lining <;> assumption)

end HedonicEditing

end Econ.Audit.BehavioralLXXIX
