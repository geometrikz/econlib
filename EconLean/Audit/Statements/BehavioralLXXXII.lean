/-
# Frozen statements: behavioral round 82

Headline statements of `Behavioral/BassDiffusion.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-82.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.BassDiffusion

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXXII

section BassDiffusion
open Econ.Bass Real Filter Topology


theorem frozen_bassF_zero (p q : ℝ) : bassF p q 0 = 0 := by
  first
  | exact @Econ.Bass.bassF_zero ..
  | (apply @Econ.Bass.bassF_zero <;> assumption)

theorem frozen_hasDerivAt_bassF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (bassF p q) ((p + q * bassF p q t) * (1 - bassF p q t)) t := by
  first
  | exact @Econ.Bass.hasDerivAt_bassF ..
  | (apply @Econ.Bass.hasDerivAt_bassF <;> assumption)

theorem frozen_bassF_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) : bassF p q t < 1 := by
  first
  | exact @Econ.Bass.bassF_lt_one ..
  | (apply @Econ.Bass.bassF_lt_one <;> assumption)

theorem frozen_bassF_strictMono {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : StrictMono (bassF p q) := by
  first
  | exact @Econ.Bass.bassF_strictMono ..
  | (apply @Econ.Bass.bassF_strictMono <;> assumption)

theorem frozen_bassF_tendsto_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (bassF p q) atTop (𝓝 1) := by
  first
  | exact @Econ.Bass.bassF_tendsto_one ..
  | (apply @Econ.Bass.bassF_tendsto_one <;> assumption)

theorem frozen_rate_le {p q : ℝ} (hq : 0 < q) (F : ℝ) :
    (p + q * F) * (1 - F) ≤ (p + q) ^ 2 / (4 * q) := by
  first
  | exact @Econ.Bass.rate_le ..
  | (apply @Econ.Bass.rate_le <;> assumption)

theorem frozen_rate_peak {p q : ℝ} (hq : 0 < q) :
    (p + q * ((q - p) / (2 * q))) * (1 - (q - p) / (2 * q)) = (p + q) ^ 2 / (4 * q) := by
  first
  | exact @Econ.Bass.rate_peak ..
  | (apply @Econ.Bass.rate_peak <;> assumption)

theorem frozen_bassF_peak_time {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    bassF p q (log (q / p) / (p + q)) = (q - p) / (2 * q) := by
  first
  | exact @Econ.Bass.bassF_peak_time ..
  | (apply @Econ.Bass.bassF_peak_time <;> assumption)

theorem frozen_peak_sales {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (t : ℝ) :
    deriv (bassF p q) t ≤ deriv (bassF p q) (log (q / p) / (p + q)) := by
  first
  | exact @Econ.Bass.peak_sales ..
  | (apply @Econ.Bass.peak_sales <;> assumption)

end BassDiffusion

end Econ.Audit.BehavioralLXXXII
