/-
# Frozen statements: behavioral round 53

Headline statements of `Networks/BalaGoyalOneWayStrict.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-53.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyalOneWayStrict

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLIII

section BalaGoyalOneWayStrict
open Econ.BalaGoyalOneWay Finset
open scoped Classical
variable {m : ℕ}

theorem frozen_strict_wheel_or_empty {c : ℝ} (hc : 0 ≤ c) {g : Profile m}
    (h : IsStrictNash c g) :
    g = (fun _ => ∅) ∨ IsWheel g := by
  first
  | exact @Econ.BalaGoyalOneWay.strict_wheel_or_empty ..
  | (apply @Econ.BalaGoyalOneWay.strict_wheel_or_empty <;> assumption)

theorem frozen_wheel_isWheel : IsWheel (wheel (m := m)) := by
  first
  | exact @Econ.BalaGoyalOneWay.wheel_isWheel ..
  | (apply @Econ.BalaGoyalOneWay.wheel_isWheel <;> assumption)

theorem frozen_isWheel_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) {g : Profile m}
    (hw : IsWheel g) : IsStrictNash c g := by
  first
  | exact @Econ.BalaGoyalOneWay.isWheel_strict ..
  | (apply @Econ.BalaGoyalOneWay.isWheel_strict <;> assumption)

theorem frozen_isWheel_not_strict {c : ℝ} (hc : m + 1 ≤ c) {g : Profile m} (hw : IsWheel g) :
    ¬ IsStrictNash c g := by
  first
  | exact @Econ.BalaGoyalOneWay.isWheel_not_strict ..
  | (apply @Econ.BalaGoyalOneWay.isWheel_not_strict <;> assumption)

theorem frozen_strict_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) (g : Profile m) :
    IsStrictNash c g ↔ (1 < c ∧ g = fun _ => ∅) ∨ IsWheel g := by
  first
  | exact @Econ.BalaGoyalOneWay.strict_iff ..
  | (apply @Econ.BalaGoyalOneWay.strict_iff <;> assumption)

theorem frozen_strict_iff_empty {c : ℝ} (hc1 : 1 < c) (hc : m + 1 ≤ c) (g : Profile m) :
    IsStrictNash c g ↔ g = fun _ => ∅ := by
  first
  | exact @Econ.BalaGoyalOneWay.strict_iff_empty ..
  | (apply @Econ.BalaGoyalOneWay.strict_iff_empty <;> assumption)

theorem frozen_strict_iff_pos {c : ℝ} (hc0 : 0 < c) (g : Profile m) :
    IsStrictNash c g ↔ (1 < c ∧ g = fun _ => ∅) ∨ (c < m + 1 ∧ IsWheel g) := by
  first
  | exact @Econ.BalaGoyalOneWay.strict_iff_pos ..
  | (apply @Econ.BalaGoyalOneWay.strict_iff_pos <;> assumption)

end BalaGoyalOneWayStrict

end Econ.Audit.BehavioralLIII
