/-
# Frozen statements: behavioral round 72

Headline statements of `Behavioral/GranovetterComparative.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-72.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.GranovetterComparative

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXII

section GranovetterComparative
open Econ.Granovetter Finset
variable {I : Type*} [Fintype I]

theorem frozen_outcome_le_card (θ : I → ℕ) : outcome θ ≤ Fintype.card I := by
  first
  | exact @Econ.Granovetter.outcome_le_card ..
  | (apply @Econ.Granovetter.outcome_le_card <;> assumption)

theorem frozen_outcome_anti {θ θ' : I → ℕ} (h : ∀ i, θ' i ≤ θ i) : outcome θ ≤ outcome θ' := by
  first
  | exact @Econ.Granovetter.outcome_anti ..
  | (apply @Econ.Granovetter.outcome_anti <;> assumption)

theorem frozen_outcome_eq_card_iff (θ : I → ℕ) :
    outcome θ = Fintype.card I ↔ ∀ r < Fintype.card I, r < F θ r := by
  first
  | exact @Econ.Granovetter.outcome_eq_card_iff ..
  | (apply @Econ.Granovetter.outcome_eq_card_iff <;> assumption)

theorem frozen_outcome_eq_zero_iff (θ : I → ℕ) : outcome θ = 0 ↔ ∀ i, 0 < θ i := by
  first
  | exact @Econ.Granovetter.outcome_eq_zero_iff ..
  | (apply @Econ.Granovetter.outcome_eq_zero_iff <;> assumption)

end GranovetterComparative

end Econ.Audit.BehavioralLXXII
