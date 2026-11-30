/-
# Frozen statements: bounded rationality and GE feedback (bridge B6)

Headline statements of `Bridges/Behavioral/BoundedGE.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-bounded-ge.md`). Each statement is closed by the library theorem,
so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Behavioral.BoundedGE

@[expose] public section

namespace Econ.Audit

open Finset Filter Topology Econ.PEGE

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_bge_isGE_add {A : E →L[ℝ] E} {b c u v : E} (hu : IsGE A b u) (hv : IsGE A c v) :
    IsGE A (b + c) (u + v) :=
  isGE_add hu hv

theorem frozen_bge_isGE_of_mean_zero_bias {ι : Type*} [Fintype ι] {A : E →L[ℝ] E} {b u : E}
    (hu : IsGE A b u) (w : ι → ℝ) (hw : ∑ i, w i = 1) (e : ι → E)
    (he : ∑ i, w i • e i = 0) : IsGE A (∑ i, w i • (b + e i)) u :=
  isGE_of_mean_zero_bias hu w hw e he

theorem frozen_bge_levelK_succ (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    levelK A b (k + 1) = b + A (levelK A b k) :=
  levelK_succ A b k

theorem frozen_bge_levelK_eq_sum (A : E →L[ℝ] E) (b : E) :
    ∀ k, levelK A b k = ∑ n ∈ range (k + 1), (A ^ n) b :=
  levelK_eq_sum A b

theorem frozen_bge_norm_sub_levelK_le {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    ∀ k, ‖u - levelK A b k‖ ≤ ‖A‖ ^ (k + 1) * ‖b‖ / (1 - ‖A‖) :=
  norm_sub_levelK_le hA h

theorem frozen_bge_tendsto_levelK {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    Tendsto (levelK A b) atTop (𝓝 u) :=
  tendsto_levelK hA h

theorem frozen_bge_isGE_sub {A : E →L[ℝ] E} {b c u v : E} (hu : IsGE A b u) (hv : IsGE A c v) :
    IsGE A (b - c) (u - v) :=
  isGE_sub hu hv

theorem frozen_bge_isGE_smul {A : E →L[ℝ] E} {b u : E} (r : ℝ) (hu : IsGE A b u) :
    IsGE A (r • b) (r • u) :=
  isGE_smul r hu

theorem frozen_bge_levelK_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (h : φ.comp A = φ) (b : E) :
    ∀ k, φ (levelK A b k) = (k + 1) * φ b :=
  levelK_invariant φ h b

theorem frozen_bge_norm_smul_lt {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖θ • A‖ < 1 :=
  norm_smul_lt hA hθ0 hθ1

theorem frozen_bge_levelK_not_tendsto_of_isGE :
    IsGE ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 (-1) ∧
      ∀ L : ℝ, ¬ Tendsto (levelK ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1) atTop (𝓝 L) :=
  levelK_not_tendsto_of_isGE

end Linear

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E]

omit [CompleteSpace E] [OrderClosedTopology E] in
theorem frozen_bge_levelK_mono {A : E →L[ℝ] E} (hpos : IsPositive A) {b : E} (hb : 0 ≤ b) (k : ℕ) :
    levelK A b k ≤ levelK A b (k + 1) :=
  levelK_mono hpos hb k

theorem frozen_bge_levelK_le_ge {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b u : E}
    (hb : 0 ≤ b) (h : IsGE A b u) (k : ℕ) : b ≤ levelK A b k ∧ levelK A b k ≤ u :=
  levelK_le_ge hA hpos hb h k

omit [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
theorem frozen_bge_isGE_attnGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (b : E) : IsGE (θ • A) b (attnGE A θ b) :=
  isGE_attnGE hA hθ0 hθ1 b

omit [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
theorem frozen_bge_attnGE_zero (A : E →L[ℝ] E) (b : E) : attnGE A 0 b = b :=
  attnGE_zero A b

omit [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
theorem frozen_bge_attnGE_one {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    attnGE A 1 b = u :=
  attnGE_one hA h

theorem frozen_bge_attnGE_mono [PosSMulMono ℝ E] {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b : E} (hb : 0 ≤ b)
    {θ θ' : ℝ} (hθ0 : 0 ≤ θ) (hθθ' : θ ≤ θ') (hθ'1 : θ' ≤ 1) :
    attnGE A θ b ≤ attnGE A θ' b :=
  attnGE_mono hA hpos hb hθ0 hθθ' hθ'1

theorem frozen_bge_bias_amplified {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b c u u' : E}
    (hc : 0 ≤ c) (hu : IsGE A b u) (hu' : IsGE A (b + c) u') :
    IsGE A c (u' - u) ∧ c ≤ u' - u :=
  bias_amplified hA hpos hc hu hu'

end Order

end Econ.Audit
