/-
# Frozen statements: behavioral round 70

Headline statements of `Networks/FriendshipParadox.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-70.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.FriendshipParadox

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXX

section FriendshipParadox
open Econ.FriendshipParadox Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem frozen_friendship_paradox : (∑ i, d G i) ^ 2 ≤ Fintype.card V * ∑ i, d G i ^ 2 := by
  first
  | exact @Econ.FriendshipParadox.friendship_paradox ..
  | (apply @Econ.FriendshipParadox.friendship_paradox <;> assumption)

theorem frozen_card_mul_sum_sq_sub (x : V → ℝ) :
    2 * (Fintype.card V * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) = ∑ i, ∑ j, (x i - x j) ^ 2 := by
  first
  | exact @Econ.FriendshipParadox.card_mul_sum_sq_sub ..
  | (apply @Econ.FriendshipParadox.card_mul_sum_sq_sub <;> assumption)

theorem frozen_friendship_paradox_eq_iff :
    (∑ i, d G i) ^ 2 = Fintype.card V * ∑ i, d G i ^ 2 ↔ ∀ i j, G.degree i = G.degree j := by
  first
  | exact @Econ.FriendshipParadox.friendship_paradox_eq_iff ..
  | (apply @Econ.FriendshipParadox.friendship_paradox_eq_iff <;> assumption)

theorem frozen_friends_mean_ge : ∑ i, d G i ≤ ∑ i, friendMean G i := by
  first
  | exact @Econ.FriendshipParadox.friends_mean_ge ..
  | (apply @Econ.FriendshipParadox.friends_mean_ge <;> assumption)

end FriendshipParadox

end Econ.Audit.BehavioralLXX
