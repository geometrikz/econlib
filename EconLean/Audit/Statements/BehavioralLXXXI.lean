/-
# Frozen statements: behavioral round 81

Headline statements of `Behavioral/CondorcetJuryLimit.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-81.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.CondorcetJuryLimit

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXXI

section CondorcetJuryLimit
open Econ.CondorcetJury Finset Filter Topology


theorem frozen_sum_bin (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), bin n p k = 1 := by
  first
  | exact @Econ.CondorcetJury.sum_bin ..
  | (apply @Econ.CondorcetJury.sum_bin <;> assumption)

theorem frozen_one_sub_maj (m : ℕ) (p : ℝ) :
    1 - maj m p = ∑ k ∈ range (m + 1), bin (2 * m + 1) p k := by
  first
  | exact @Econ.CondorcetJury.one_sub_maj ..
  | (apply @Econ.CondorcetJury.one_sub_maj <;> assumption)

theorem frozen_maj_le_one (m : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : maj m p ≤ 1 := by
  first
  | exact @Econ.CondorcetJury.maj_le_one ..
  | (apply @Econ.CondorcetJury.maj_le_one <;> assumption)

theorem frozen_one_sub_maj_le (m : ℕ) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    1 - maj m p ≤ (1 - p) * (4 * p * (1 - p)) ^ m := by
  first
  | exact @Econ.CondorcetJury.one_sub_maj_le ..
  | (apply @Econ.CondorcetJury.one_sub_maj_le <;> assumption)

theorem frozen_maj_tendsto_one {p : ℝ} (h0 : 1 / 2 < p) (h1 : p ≤ 1) :
    Tendsto (fun m => maj m p) atTop (𝓝 1) := by
  first
  | exact @Econ.CondorcetJury.maj_tendsto_one ..
  | (apply @Econ.CondorcetJury.maj_tendsto_one <;> assumption)

end CondorcetJuryLimit

end Econ.Audit.BehavioralLXXXI
