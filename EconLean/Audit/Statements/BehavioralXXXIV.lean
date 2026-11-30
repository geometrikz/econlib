/-
# Frozen statements: behavioral round 34

Headline statements of `Behavioral/RabinCalibration.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-34.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.RabinCalibration

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXIV

section RabinCalibration
open Econ.RabinCalibration


theorem frozen_three_point {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) : (c - b) * u a + (b - a) * u c ≤ (c - a) * u b := by
  first
  | exact @Econ.RabinCalibration.three_point ..
  | (apply @Econ.RabinCalibration.three_point <;> assumption)

theorem frozen_incr_anti {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) {x y d : ℝ} (hxy : x ≤ y)
    (hd : 0 ≤ d) : u (y + d) - u y ≤ u (x + d) - u x := by
  first
  | exact @Econ.RabinCalibration.incr_anti ..
  | (apply @Econ.RabinCalibration.incr_anti <;> assumption)

theorem frozen_calibration {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) (hm : Monotone u) {ℓ g : ℝ}
    (hℓ : 0 < ℓ) (hg : ℓ < g) (hrej : ∀ w, Rejects u w ℓ g) {L : ℝ}
    (hL : 2 * g * ℓ / (g - ℓ) + ℓ ≤ L) (w G : ℝ) : Rejects u w L G := by
  first
  | exact @Econ.RabinCalibration.calibration ..
  | (apply @Econ.RabinCalibration.calibration <;> assumption)

theorem frozen_calibration_100_110 {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    (hrej : ∀ w, Rejects u w 100 110) (w G : ℝ) : Rejects u w 2300 G := by
  first
  | exact @Econ.RabinCalibration.calibration_100_110 ..
  | (apply @Econ.RabinCalibration.calibration_100_110 <;> assumption)

theorem frozen_cara_concave : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (-x)) := by
  first
  | exact @Econ.RabinCalibration.cara_concave ..
  | (apply @Econ.RabinCalibration.cara_concave <;> assumption)

theorem frozen_cara_monotone : Monotone (fun x : ℝ => -Real.exp (-x)) := by
  first
  | exact @Econ.RabinCalibration.cara_monotone ..
  | (apply @Econ.RabinCalibration.cara_monotone <;> assumption)

theorem frozen_cara_rejects (w : ℝ) : Rejects (fun x : ℝ => -Real.exp (-x)) w 1 2 := by
  first
  | exact @Econ.RabinCalibration.cara_rejects ..
  | (apply @Econ.RabinCalibration.cara_rejects <;> assumption)

theorem frozen_cara100_concave : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (-(x / 100))) := by
  first
  | exact @Econ.RabinCalibration.cara100_concave ..
  | (apply @Econ.RabinCalibration.cara100_concave <;> assumption)

theorem frozen_cara100_monotone : Monotone (fun x : ℝ => -Real.exp (-(x / 100))) := by
  first
  | exact @Econ.RabinCalibration.cara100_monotone ..
  | (apply @Econ.RabinCalibration.cara100_monotone <;> assumption)

theorem frozen_cara100_rejects (w : ℝ) : Rejects (fun x : ℝ => -Real.exp (-(x / 100))) w 100 110 := by
  first
  | exact @Econ.RabinCalibration.cara100_rejects ..
  | (apply @Econ.RabinCalibration.cara100_rejects <;> assumption)

theorem frozen_cara100_calibrates (w G : ℝ) : Rejects (fun x : ℝ => -Real.exp (-(x / 100))) w 2300 G := by
  first
  | exact @Econ.RabinCalibration.cara100_calibrates ..
  | (apply @Econ.RabinCalibration.cara100_calibrates <;> assumption)

end RabinCalibration

end Econ.Audit.BehavioralXXXIV
