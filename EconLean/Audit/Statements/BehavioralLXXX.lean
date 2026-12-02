/-
# Frozen statements: behavioral round 80

Headline statements of `Behavioral/CondorcetJury.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-80.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.CondorcetJury

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXX

section CondorcetJury
open Econ.CondorcetJury Finset


theorem frozen_tail_succ (n : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ n) :
    tail (n + 1) p (j + 1) = tail n p (j + 1) + p * bin n p j := by
  first
  | exact @Econ.CondorcetJury.tail_succ ..
  | (apply @Econ.CondorcetJury.tail_succ <;> assumption)

theorem frozen_maj_succ (m : ℕ) (p : ℝ) :
    maj (m + 1) p - maj m p =
      ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
  first
  | exact @Econ.CondorcetJury.maj_succ ..
  | (apply @Econ.CondorcetJury.maj_succ <;> assumption)

theorem frozen_maj_zero (p : ℝ) : maj 0 p = p := by
  first
  | exact @Econ.CondorcetJury.maj_zero ..
  | (apply @Econ.CondorcetJury.maj_zero <;> assumption)

theorem frozen_maj_strictMono {p : ℝ} (h1 : 1 / 2 < p) (h2 : p < 1) : StrictMono (maj · p) := by
  first
  | exact @Econ.CondorcetJury.maj_strictMono ..
  | (apply @Econ.CondorcetJury.maj_strictMono <;> assumption)

theorem frozen_maj_gt {p : ℝ} (h1 : 1 / 2 < p) (h2 : p < 1) {m : ℕ} (hm : 0 < m) : p < maj m p := by
  first
  | exact @Econ.CondorcetJury.maj_gt ..
  | (apply @Econ.CondorcetJury.maj_gt <;> assumption)

theorem frozen_maj_half (m : ℕ) : maj m (1 / 2) = 1 / 2 := by
  first
  | exact @Econ.CondorcetJury.maj_half ..
  | (apply @Econ.CondorcetJury.maj_half <;> assumption)

theorem frozen_maj_strictAnti {p : ℝ} (h1 : 0 < p) (h2 : p < 1 / 2) : StrictAnti (maj · p) := by
  first
  | exact @Econ.CondorcetJury.maj_strictAnti ..
  | (apply @Econ.CondorcetJury.maj_strictAnti <;> assumption)

end CondorcetJury

end Econ.Audit.BehavioralLXXX
