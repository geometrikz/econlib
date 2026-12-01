/-
# Frozen statements: behavioral round 57

Headline statements of `Networks/CoAuthorStability.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-57.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.CoAuthorStability

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLVII

section CoAuthorStability
open Econ.CoAuthor Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_matching_gain {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1)
    {i k : V} (hik : i ≠ k)
    (hn : ¬ G.Adj i k) : utility G i = 3 ∧ utility (addLink G i k) i = 13 / 4 := by
  first
  | exact @Econ.CoAuthor.matching_gain ..
  | (apply @Econ.CoAuthor.matching_gain <;> assumption)

theorem frozen_matching_not_stable {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1) {i k : V}
    (hik : i ≠ k) (hn : ¬ G.Adj i k) : ¬ IsPairwiseStable G := by
  first
  | exact @Econ.CoAuthor.matching_not_stable ..
  | (apply @Econ.CoAuthor.matching_not_stable <;> assumption)

theorem frozen_matching_not_stable_of_card {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1)
    (hcard : 4 ≤ Fintype.card V) : ¬ IsPairwiseStable G := by
  first
  | exact @Econ.CoAuthor.matching_not_stable_of_card ..
  | (apply @Econ.CoAuthor.matching_not_stable_of_card <;> assumption)

theorem frozen_efficient_not_stable
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1)
    (hcard : 4 ≤ Fintype.card V) {G : SimpleGraph V}
    (heff : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], value H ≤ value G) :
    ¬ IsPairwiseStable G := by
  first
  | exact @Econ.CoAuthor.efficient_not_stable ..
  | (apply @Econ.CoAuthor.efficient_not_stable <;> assumption)

theorem frozen_pair_stable : IsPairwiseStable (pairs 1) := by
  first
  | exact @Econ.CoAuthor.pair_stable ..
  | (apply @Econ.CoAuthor.pair_stable <;> assumption)

end CoAuthorStability

end Econ.Audit.BehavioralLVII
