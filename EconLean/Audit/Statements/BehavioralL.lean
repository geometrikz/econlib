/-
# Frozen statements: behavioral round 50

Headline statements of `Networks/BalaGoyalOneWay.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-50.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyalOneWay

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralL

section BalaGoyalOneWay
open Econ.BalaGoyalOneWay Finset
open scoped Classical
variable {m : ℕ}

theorem frozen_observes_wheel (i b : Fin (m + 2)) : Observes (wheel (m := m)) i b := by
  first
  | exact @Econ.BalaGoyalOneWay.observes_wheel ..
  | (apply @Econ.BalaGoyalOneWay.observes_wheel <;> assumption)

theorem frozen_reach_wheel (i : Fin (m + 2)) : reach (wheel (m := m)) i = m + 2 := by
  first
  | exact @Econ.BalaGoyalOneWay.reach_wheel ..
  | (apply @Econ.BalaGoyalOneWay.reach_wheel <;> assumption)

theorem frozen_not_observes_next (i : Fin (m + 2)) {s : Finset (Fin (m + 2))} (hs : i + 1 ∉ s) :
    reach (Function.update (wheel (m := m)) i s) i ≤ m + 1 := by
  first
  | exact @Econ.BalaGoyalOneWay.not_observes_next ..
  | (apply @Econ.BalaGoyalOneWay.not_observes_next <;> assumption)

theorem frozen_wheel_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) :
    IsStrictNash c (wheel (m := m)) := by
  first
  | exact @Econ.BalaGoyalOneWay.wheel_strict ..
  | (apply @Econ.BalaGoyalOneWay.wheel_strict <;> assumption)

end BalaGoyalOneWay

end Econ.Audit.BehavioralL
