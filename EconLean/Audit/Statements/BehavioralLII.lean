/-
# Frozen statements: behavioral round 52

Headline statements of `Networks/BalaGoyalOneWayNash.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-52.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyalOneWayNash

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLII

section BalaGoyalOneWayNash
open Econ.BalaGoyalOneWay Finset
open scoped Classical
variable {m : ℕ}

theorem frozen_wheel_nash {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) : IsNash c (wheel (m := m)) := by
  first
  | exact @Econ.BalaGoyalOneWay.wheel_nash ..
  | (apply @Econ.BalaGoyalOneWay.wheel_nash <;> assumption)

theorem frozen_observes_all_of_nash {c : ℝ} (hc : c < 1) {g : Profile m} (h : IsNash c g)
    (i j : Fin (m + 2)) : Observes g i j := by
  first
  | exact @Econ.BalaGoyalOneWay.observes_all_of_nash ..
  | (apply @Econ.BalaGoyalOneWay.observes_all_of_nash <;> assumption)

theorem frozen_nash_sponsors_link {c : ℝ} (hc : c < 1) {g : Profile m} (h : IsNash c g)
    (i : Fin (m + 2)) : (g i).Nonempty := by
  first
  | exact @Econ.BalaGoyalOneWay.nash_sponsors_link ..
  | (apply @Econ.BalaGoyalOneWay.nash_sponsors_link <;> assumption)

theorem frozen_reach_from_empty (i : Fin (m + 2)) (s : Finset (Fin (m + 2))) :
    reach (Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i s) i ≤
      (s.erase i).card + 1 := by
  first
  | exact @Econ.BalaGoyalOneWay.reach_from_empty ..
  | (apply @Econ.BalaGoyalOneWay.reach_from_empty <;> assumption)

theorem frozen_empty_strict_iff {c : ℝ} :
    IsStrictNash c (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) ↔ 1 < c := by
  first
  | exact @Econ.BalaGoyalOneWay.empty_strict_iff ..
  | (apply @Econ.BalaGoyalOneWay.empty_strict_iff <;> assumption)

end BalaGoyalOneWayNash

end Econ.Audit.BehavioralLII
