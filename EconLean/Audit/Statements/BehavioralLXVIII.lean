/-
# Frozen statements: behavioral round 68

Headline statements of `Networks/PublicGoodsStability.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-68.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.PublicGoodsStability

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXVIII

section PublicGoodsStability
open Econ.PublicGoodsNetwork Finset Filter Topology
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem frozen_br_eq_spec {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card)
    {z : V → ℝ} (hz0 : ∀ j ∉ S, z j = 0) (hzS : ∀ i ∈ S, e / 2 ≤ z i)
    (hnn : ∀ i, 0 ≤ z i) : br G e z = spec e S := by
  first
  | exact @Econ.PublicGoodsNetwork.br_eq_spec ..
  | (apply @Econ.PublicGoodsNetwork.br_eq_spec <;> assumption)

theorem frozen_br_br_eq {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card)
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hρ : ∀ i, |y i - spec e S i| ≤ e / (2 * (Fintype.card V + 1))) :
    br G e (br G e y) = spec e S := by
  first
  | exact @Econ.PublicGoodsNetwork.br_br_eq ..
  | (apply @Econ.PublicGoodsNetwork.br_br_eq <;> assumption)

theorem frozen_stable_of_two {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card) :
    IsStable G e (spec e S) := by
  first
  | exact @Econ.PublicGoodsNetwork.stable_of_two ..
  | (apply @Econ.PublicGoodsNetwork.stable_of_two <;> assumption)

theorem frozen_pair_not_stable {e : ℝ} (he : 0 < e) :
    ¬ IsStable (⊤ : SimpleGraph (Fin 2)) e (spec e {0}) := by
  first
  | exact @Econ.PublicGoodsNetwork.pair_not_stable ..
  | (apply @Econ.PublicGoodsNetwork.pair_not_stable <;> assumption)

end PublicGoodsStability

end Econ.Audit.BehavioralLXVIII
