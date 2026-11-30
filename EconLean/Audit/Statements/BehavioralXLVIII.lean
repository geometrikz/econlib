/-
# Frozen statements: behavioral round 48

Headline statements of `Networks/BalaGoyal.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-48.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BalaGoyal

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLVIII

section BalaGoyal
open Econ.BalaGoyal SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

theorem frozen_connected_of_nash {c : ℝ} (hc : c < 1) {g : Profile n} (h : IsNash c g)
    (i j : Fin n) : (net g).Reachable i j := by
  first
  | exact @Econ.BalaGoyal.connected_of_nash ..
  | (apply @Econ.BalaGoyal.connected_of_nash <;> assumption)

theorem frozen_not_nash_of_redundant {c : ℝ} (hc : 0 < c) {g : Profile n} {i j : Fin n}
    (hj : j ∈ g i) (hr : (net (Function.update g i ((g i).erase j))).Reachable i j) :
    ¬ IsNash c g := by
  first
  | exact @Econ.BalaGoyal.not_nash_of_redundant ..
  | (apply @Econ.BalaGoyal.not_nash_of_redundant <;> assumption)

theorem frozen_bridge_of_nash {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) {i j : Fin n}
    (hj : j ∈ g i) : ¬ ((net g).deleteEdges {s(i, j)}).Reachable i j := by
  first
  | exact @Econ.BalaGoyal.bridge_of_nash ..
  | (apply @Econ.BalaGoyal.bridge_of_nash <;> assumption)

theorem frozen_no_double_link {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) {i j : Fin n}
    (hij : i ≠ j) (hj : j ∈ g i) : i ∉ g j := by
  first
  | exact @Econ.BalaGoyal.no_double_link ..
  | (apply @Econ.BalaGoyal.no_double_link <;> assumption)

theorem frozen_nash_forest {c : ℝ} (hc0 : 0 < c) {g : Profile n} (h : IsNash c g) :
    (net g).IsAcyclic := by
  first
  | exact @Econ.BalaGoyal.nash_forest ..
  | (apply @Econ.BalaGoyal.nash_forest <;> assumption)

theorem frozen_nash_tree {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {g : Profile n} (h : IsNash c g) :
    (∀ i j, (net g).Reachable i j) ∧ (net g).IsAcyclic := by
  first
  | exact @Econ.BalaGoyal.nash_tree ..
  | (apply @Econ.BalaGoyal.nash_tree <;> assumption)

theorem frozen_centerStar_nash {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (o : Fin n) :
    IsNash c (centerStar o) := by
  first
  | exact @Econ.BalaGoyal.centerStar_nash ..
  | (apply @Econ.BalaGoyal.centerStar_nash <;> assumption)

theorem frozen_empty_nash_iff {c : ℝ} (hn : 2 ≤ n) : IsNash c (fun _ : Fin n => ∅) ↔ 1 ≤ c := by
  first
  | exact @Econ.BalaGoyal.empty_nash_iff ..
  | (apply @Econ.BalaGoyal.empty_nash_iff <;> assumption)

end BalaGoyal

end Econ.Audit.BehavioralXLVIII
