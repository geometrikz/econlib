/-
# Frozen statements: behavioral round 51

Headline statements of `Networks/BalaGoyalCharacterize.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-51.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyalCharacterize

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLI

section BalaGoyalCharacterize
open Econ.BalaGoyal SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

theorem frozen_reach_switch {g : Profile n} {i j l : Fin n} (hij : i ≠ j) (hj : j ∈ g i)
    (hli : l ≠ i) (hjl : (net g).Adj j l) :
    reach g i ≤ reach (Function.update g i (insert l ((g i).erase j))) i := by
  first
  | exact @Econ.BalaGoyal.reach_switch ..
  | (apply @Econ.BalaGoyal.reach_switch <;> assumption)

theorem frozen_strict_target_leaf {c : ℝ} (hc : 0 ≤ c) {g : Profile n} (h : IsStrictNash c g)
    {i j : Fin n} (hij : i ≠ j) (hj : j ∈ g i) (l : Fin n) (hjl : (net g).Adj j l) : l = i := by
  first
  | exact @Econ.BalaGoyal.strict_target_leaf ..
  | (apply @Econ.BalaGoyal.strict_target_leaf <;> assumption)

theorem frozen_no_self_link {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) (i : Fin n) :
    i ∉ g i := by
  first
  | exact @Econ.BalaGoyal.no_self_link ..
  | (apply @Econ.BalaGoyal.no_self_link <;> assumption)

theorem frozen_sponsor_not_target {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsStrictNash c g)
    {i j k : Fin n} (hj : j ∈ g i) (hi : i ∈ g k) : False := by
  exact Econ.BalaGoyal.sponsor_not_target hc h hj hi

theorem frozen_strict_iff_centerStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hn : 2 ≤ n)
    (g : Profile n) : IsStrictNash c g ↔ ∃ o, g = centerStar o := by
  first
  | exact @Econ.BalaGoyal.strict_iff_centerStar ..
  | (apply @Econ.BalaGoyal.strict_iff_centerStar <;> assumption)

theorem frozen_strict_iff_empty {c : ℝ} (hc : 1 < c) (g : Profile n) :
    IsStrictNash c g ↔ g = fun _ => ∅ := by
  first
  | exact @Econ.BalaGoyal.strict_iff_empty ..
  | (apply @Econ.BalaGoyal.strict_iff_empty <;> assumption)

end BalaGoyalCharacterize

end Econ.Audit.BehavioralLI
