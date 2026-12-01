/-
# Frozen statements: behavioral round 54

Headline statements of `Networks/PublicGoods.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-54.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.PublicGoods

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLIV

section PublicGoods
open Econ.PublicGoodsNetwork Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem frozen_isNash_iff {b : ℝ → ℝ} {c e : ℝ} (hf : SinglePeaked (fun z => b z - c * z) e)
    (x : V → ℝ) : IsNash G b c x ↔ ∀ i, x i = max 0 (e - nbrSum G x i) := by
  first
  | exact @Econ.PublicGoodsNetwork.isNash_iff ..
  | (apply @Econ.PublicGoodsNetwork.isNash_iff <;> assumption)

theorem frozen_spec_isNash_iff {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (S : Finset V) :
    IsNash G b c (spec e S) ↔ IsMaximalIndep G S := by
  first
  | exact @Econ.PublicGoodsNetwork.spec_isNash_iff ..
  | (apply @Econ.PublicGoodsNetwork.spec_isNash_iff <;> assumption)

theorem frozen_exists_maximalIndep (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S, IsMaximalIndep G S := by
  first
  | exact @Econ.PublicGoodsNetwork.exists_maximalIndep ..
  | (apply @Econ.PublicGoodsNetwork.exists_maximalIndep <;> assumption)

theorem frozen_exists_spec_nash {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) :
    ∃ S : Finset V, IsNash G b c (spec e S) := by
  first
  | exact @Econ.PublicGoodsNetwork.exists_spec_nash ..
  | (apply @Econ.PublicGoodsNetwork.exists_spec_nash <;> assumption)

theorem frozen_complete_isNash_iff [Nonempty V] {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : V → ℝ) :
    IsNash (⊤ : SimpleGraph V) b c x ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = e := by
  first
  | exact @Econ.PublicGoodsNetwork.complete_isNash_iff ..
  | (apply @Econ.PublicGoodsNetwork.complete_isNash_iff <;> assumption)

theorem frozen_quadratic_singlePeaked (c e : ℝ) :
    SinglePeaked (fun z => (c * z - (z - e) ^ 2) - c * z) e := by
  first
  | exact @Econ.PublicGoodsNetwork.quadratic_singlePeaked ..
  | (apply @Econ.PublicGoodsNetwork.quadratic_singlePeaked <;> assumption)

end PublicGoods

end Econ.Audit.BehavioralLIV
