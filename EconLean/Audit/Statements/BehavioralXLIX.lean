/-
# Frozen statements: behavioral round 49

Headline statements of `Networks/BalaGoyalStrict.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-49.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyalStrict

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLIX

section BalaGoyalStrict
open Econ.BalaGoyal SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

theorem frozen_centerStar_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (o : Fin n) :
    IsStrictNash c (centerStar o) := by
  first
  | exact @Econ.BalaGoyal.centerStar_strict ..
  | (apply @Econ.BalaGoyal.centerStar_strict <;> assumption)

theorem frozen_empty_strict {c : ℝ} (hc : 1 < c) : IsStrictNash c (fun _ : Fin n => ∅) := by
  first
  | exact @Econ.BalaGoyal.empty_strict ..
  | (apply @Econ.BalaGoyal.empty_strict <;> assumption)

theorem frozen_reach_periStar (o i : Fin n) : reach (periStar o) i = n := by
  first
  | exact @Econ.BalaGoyal.reach_periStar ..
  | (apply @Econ.BalaGoyal.reach_periStar <;> assumption)

theorem frozen_periStar_nash {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ) - 1) (o : Fin n) :
    IsNash c (periStar o) := by
  first
  | exact @Econ.BalaGoyal.periStar_nash ..
  | (apply @Econ.BalaGoyal.periStar_nash <;> assumption)

end BalaGoyalStrict

end Econ.Audit.BehavioralXLIX
