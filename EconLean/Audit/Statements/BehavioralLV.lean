/-
# Frozen statements: behavioral round 55

Headline statements of `Networks/PublicGoodsStar.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-55.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.PublicGoodsStar

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLV

section PublicGoodsStar
open Econ.PublicGoodsNetwork Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem frozen_nash_cover {b : ℝ → ℝ} {c e : ℝ}
    (hf : SinglePeaked (fun z => b z - c * z) e)
    {x : V → ℝ} (h : IsNash G b c x) (i : V) : e ≤ x i + nbrSum G x i := by
  exact Econ.PublicGoodsNetwork.nash_cover hf h i

theorem frozen_nash_active {b : ℝ → ℝ} {c e : ℝ}
    (hf : SinglePeaked (fun z => b z - c * z) e)
    {x : V → ℝ} (h : IsNash G b c x) {i : V} (hi : 0 < x i) : x i + nbrSum G x i = e := by
  exact Econ.PublicGoodsNetwork.nash_active hf h hi

theorem frozen_nash_full_nbr {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) {x : V → ℝ} (h : IsNash G b c x) {i j : V}
    (hi : x i = e) (hij : G.Adj i j) : x j = 0 := by
  exact Econ.PublicGoodsNetwork.nash_full_nbr he hf h hi hij

theorem frozen_nash_full_indep {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) {x : V → ℝ} (h : IsNash G b c x) {i j : V}
    (hi : x i = e) (hj : x j = e) : ¬ G.Adj i j := by
  exact Econ.PublicGoodsNetwork.nash_full_indep he hf h hi hj

theorem frozen_bot_isNash_iff {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : V → ℝ) :
    IsNash (⊥ : SimpleGraph V) b c x ↔ x = fun _ => e := by
  exact Econ.PublicGoodsNetwork.bot_isNash_iff he hf x

theorem frozen_star_one_eq_top : PublicGoodsNetwork.star 1 = ⊤ := by
  exact Econ.PublicGoodsNetwork.star_one_eq_top

theorem frozen_star_isNash_iff {k : ℕ} (hk : 2 ≤ k) {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : Fin (k + 1) → ℝ) :
    IsNash (PublicGoodsNetwork.star k) b c x ↔ x = spec e {0} ∨ x = spec e (univ.erase 0) := by
  exact Econ.PublicGoodsNetwork.star_isNash_iff hk he hf x

end PublicGoodsStar

end Econ.Audit.BehavioralLV
