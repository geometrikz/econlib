/-
# Frozen statements: behavioral round 76

Headline statements of `Networks/Homophily.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-76.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.Homophily

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXVI

section Homophily
open Econ.Homophily Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem frozen_weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : V → Bool) : 0 ≤ weight p x := by
  first
  | exact @Econ.Homophily.weight_nonneg ..
  | (apply @Econ.Homophily.weight_nonneg <;> assumption)

theorem frozen_sum_weight (p : ℝ) : ∑ x : V → Bool, weight p x = 1 := by
  first
  | exact @Econ.Homophily.sum_weight ..
  | (apply @Econ.Homophily.sum_weight <;> assumption)

theorem frozen_prob_cross (p : ℝ) {i j : V} (hij : i ≠ j) :
    ∑ x : V → Bool, weight p x * ind (decide (x i ≠ x j)) = 2 * p * (1 - p) := by
  first
  | exact @Econ.Homophily.prob_cross ..
  | (apply @Econ.Homophily.prob_cross <;> assumption)

theorem frozen_expected_cross (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    (∑ x : V → Bool, weight p x * crossPairs G x) / 2 = 2 * p * (1 - p) * #G.edgeFinset := by
  first
  | exact @Econ.Homophily.expected_cross ..
  | (apply @Econ.Homophily.expected_cross <;> assumption)

theorem frozen_coleman_le_one {w h : ℝ} (hw : w < 1) (hh : h ≤ 1) : coleman w h ≤ 1 := by
  first
  | exact @Econ.Homophily.coleman_le_one ..
  | (apply @Econ.Homophily.coleman_le_one <;> assumption)

theorem frozen_coleman_eq_one_iff {w h : ℝ} (hw : w < 1) : coleman w h = 1 ↔ h = 1 := by
  first
  | exact @Econ.Homophily.coleman_eq_one_iff ..
  | (apply @Econ.Homophily.coleman_eq_one_iff <;> assumption)

theorem frozen_coleman_pos_iff {w h : ℝ} (hw : w < 1) : 0 < coleman w h ↔ w < h := by
  first
  | exact @Econ.Homophily.coleman_pos_iff ..
  | (apply @Econ.Homophily.coleman_pos_iff <;> assumption)

theorem frozen_coleman_eq_zero_iff {w h : ℝ} (hw : w < 1) : coleman w h = 0 ↔ h = w := by
  first
  | exact @Econ.Homophily.coleman_eq_zero_iff ..
  | (apply @Econ.Homophily.coleman_eq_zero_iff <;> assumption)

end Homophily

end Econ.Audit.BehavioralLXXVI
