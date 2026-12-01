/-
# Frozen statements: behavioral round 58

Headline statements of `Networks/CoAuthorComplete.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-58.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.CoAuthorComplete

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLVIII

section CoAuthorComplete
open Econ.CoAuthor Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_utility_top (h2 : 2 ≤ Fintype.card V) (i : V) :
    utility (⊤ : SimpleGraph V) i = 2 + 1 / ((Fintype.card V : ℝ) - 1) := by
  first
  | exact @Econ.CoAuthor.utility_top ..
  | (apply @Econ.CoAuthor.utility_top <;> assumption)

theorem frozen_utility_top_delete_le {i j : V} (hij : i ≠ j) :
    utility ((⊤ : SimpleGraph V).deleteEdges {s(i, j)}) i ≤ 2 := by
  first
  | exact @Econ.CoAuthor.utility_top_delete_le ..
  | (apply @Econ.CoAuthor.utility_top_delete_le <;> assumption)

theorem frozen_top_stable : IsPairwiseStable (⊤ : SimpleGraph V) := by
  first
  | exact @Econ.CoAuthor.top_stable ..
  | (apply @Econ.CoAuthor.top_stable <;> assumption)

theorem frozen_value_top (h2 : 2 ≤ Fintype.card V) :
    value (⊤ : SimpleGraph V) = Fintype.card V * (2 + 1 / ((Fintype.card V : ℝ) - 1)) := by
  first
  | exact @Econ.CoAuthor.value_top ..
  | (apply @Econ.CoAuthor.value_top <;> assumption)

theorem frozen_value_top_lt (h3 : 3 ≤ Fintype.card V) :
    value (⊤ : SimpleGraph V) < 3 * Fintype.card V := by
  first
  | exact @Econ.CoAuthor.value_top_lt ..
  | (apply @Econ.CoAuthor.value_top_lt <;> assumption)

theorem frozen_top_not_efficient (h3 : 3 ≤ Fintype.card V)
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), value (⊤ : SimpleGraph V) < value H := by
  first
  | exact @Econ.CoAuthor.top_not_efficient ..
  | (apply @Econ.CoAuthor.top_not_efficient <;> assumption)

end CoAuthorComplete

end Econ.Audit.BehavioralLVIII
