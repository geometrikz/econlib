/-
# Bounded rationality and general-equilibrium feedback (bridge B6)

When do behavioral deviations matter in aggregate? In the linear PE/GE
system `u = b + A u` of `Bridges/Equilibrium/PartialGeneral`, three
reduced-form behavioral departures act on different objects.

* **Finite rounds of feedback (level-`k` reduced form).** `u_0 = b` and
  `u_{k+1} = b + A u_k` (`levelK_succ`), so `u_k = ∑_{n ≤ k} Aⁿ b`
  (`levelK_eq_sum`): `u_k` includes `k` rounds of GE feedback. In the
  numbering of García-Schmidt and Woodford (2019, AER) and Farhi and Werning
  (2019, AER), where level-0 beliefs are the steady state, `u_k` is the
  level-`(k+1)` outcome. In those papers only expectations of *future*
  aggregates are iterated while the current period clears; read `A` as that
  expectational feedback, with within-period equilibrium folded into `b`
  (so `b` is then not literally the PE impulse).
  `norm_sub_levelK_le`, `tendsto_levelK`: **in the contractive case**
  `‖A‖ < 1`, `u_k` converges to the rational-expectations response with error
  at most `‖A‖^{k+1} ‖b‖ / (1 - ‖A‖)`. Convergence is not automatic when a GE
  response exists: `levelK_not_tendsto_of_isGE` gives a one-dimensional
  economy with feedback `2` and impulse `1` whose GE response `-1` exists
  while `u_k = 2^{k+1} - 1` diverges. `levelK_invariant` is a different
  phenomenon: under an invariant functional (`φ ∘ A = φ`, e.g. the households'
  present-value budget in an incomplete-markets Keynesian cross, where
  `‖A‖ ≥ 1` by `one_le_norm_of_invariant`) `φ (u_k) = (k + 1) φ (b)`; when
  `φ b ≠ 0` there is no GE response at all (`map_pe_eq_zero_of_invariant`),
  so the growth reflects non-existence rather than failed convergence.
  (García-Schmidt and Woodford's non-convergence under long interest-rate
  pegs is analogous to the first phenomenon, in a dynamic model with
  continuous belief revision; it is not formalized here.) In the witness the GE
  response has the opposite sign to the impulse: an equilibrium that iterated
  reasoning does not select.
  `levelK_mono`, `levelK_le_ge`: with aggregate positive feedback (`A`
  order-preserving), `‖A‖ < 1` and `b ≥ 0`, `u_k` rises with `k` and stays
  between `b` and the GE response: in this case bounded depth of
  reasoning **dampens** GE amplification.
* **Uniform attenuation of the feedback** (in the spirit of Gabaix 2020, AER,
  and Angeletos and Lian 2018, AER): agents respond as if the feedback were
  `θ A`, `0 ≤ θ ≤ 1` (`attnGE`). Gabaix's cognitive discounting instead
  discounts future deviations by `mʰ`, compounding with the horizon `h`; that
  horizon-dependent form is not formalized. `attnGE_mono`: in an ordered
  vector space (`PosSMulMono`), with positive feedback, `‖A‖ < 1` and `b ≥ 0`
  the response is monotone in `θ`, from the impulse `b` (`θ = 0`,
  `attnGE_zero`) to the rational GE response (`θ = 1`, `attnGE_one`).
* **Additive biases in the impulse.** `isGE_add`, `isGE_sub`, `isGE_smul`:
  responses are linear in the impulse. `isGE_of_mean_zero_bias` (an
  accounting identity): if every agent faces the same feedback and agents'
  additive impulse biases cancel exactly in the weighted aggregate, the
  aggregate GE response is the unbiased one. `bias_amplified`: a common bias
  `c` moves the aggregate response by exactly the GE response to `c` (the same
  multiplier as fundamentals), which is at least `c` when `c ≥ 0` under
  positive feedback and `‖A‖ < 1`.

**Scope.** Linear model; the feedback `A`, the weights and the biases are
primitives. The level-`k` object is the linear reduced form "iterate the
feedback `k` times", not a game-theoretic model with heterogeneous levels in
the population. Belief biases that change the feedback itself across agents
(heterogeneous MPCs, Angeletos–Lian-type dispersed information) are not
covered by the bias results. Negative (strategic-substitutes) feedback is
covered by the convergence results when `‖A‖ < 1`; only the order results
(`levelK_mono`, `levelK_le_ge`, `attnGE_mono`, `bias_amplified`) need positive
feedback. Nonlinear feedback is not covered.
-/
module

public import EconLean.Bridges.Equilibrium.PartialGeneral

@[expose] public section

noncomputable section

namespace Econ
namespace PEGE

open Finset Filter Topology

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- GE responses add: the response to `b + c` is the sum of the responses. -/
theorem isGE_add {A : E →L[ℝ] E} {b c u v : E} (hu : IsGE A b u) (hv : IsGE A c v) :
    IsGE A (b + c) (u + v) := by
  unfold IsGE at *
  rw [map_add]
  conv_lhs => rw [hu, hv]
  abel

/-- GE responses subtract. -/
theorem isGE_sub {A : E →L[ℝ] E} {b c u v : E} (hu : IsGE A b u) (hv : IsGE A c v) :
    IsGE A (b - c) (u - v) := by
  unfold IsGE at *
  rw [map_sub]
  conv_lhs => rw [hu, hv]
  abel

/-- GE responses scale with the impulse. -/
theorem isGE_smul {A : E →L[ℝ] E} {b u : E} (r : ℝ) (hu : IsGE A b u) :
    IsGE A (r • b) (r • u) := by
  unfold IsGE at *
  rw [map_smul]
  conv_lhs => rw [hu]
  rw [smul_add]

/-- **Exactly offsetting additive biases leave the aggregate unchanged**
(an accounting identity). If agent `i`'s impulse is `b + e i`, all agents
face the same feedback `A`, and the weighted biases cancel exactly
(`∑ w i • e i = 0`, weights summing to one), the aggregate impulse is `b`,
so the aggregate GE response is the unbiased one. The identity needs no
sign restriction on the weights. -/
theorem isGE_of_mean_zero_bias {ι : Type*} [Fintype ι] {A : E →L[ℝ] E} {b u : E}
    (hu : IsGE A b u) (w : ι → ℝ) (hw : ∑ i, w i = 1) (e : ι → E)
    (he : ∑ i, w i • e i = 0) : IsGE A (∑ i, w i • (b + e i)) u := by
  simp only [smul_add, sum_add_distrib, he, add_zero, ← sum_smul, hw, one_smul]
  exact hu

/-- **Outcomes after `k` rounds of feedback** (the level-`(k+1)` outcome in
the numbering where level-0 beliefs are the steady state): `u_0 = b`,
`u_{k+1} = b + A u_k`. -/
def levelK (A : E →L[ℝ] E) (b : E) : ℕ → E
  | 0 => b
  | k + 1 => b + A (levelK A b k)

/-- The defining recursion `u_{k+1} = b + A u_k`. -/
theorem levelK_succ (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    levelK A b (k + 1) = b + A (levelK A b k) := rfl

/-- Level-`k` outcomes are partial Neumann sums. -/
theorem levelK_eq_sum (A : E →L[ℝ] E) (b : E) :
    ∀ k, levelK A b k = ∑ n ∈ range (k + 1), (A ^ n) b
  | 0 => by simp [levelK]
  | k + 1 => by
    rw [levelK_succ, levelK_eq_sum A b k, map_sum,
      sum_range_succ' (fun n => (A ^ n) b) (k + 1), pow_zero, add_comm]
    congr 1
    exact sum_congr rfl fun n _ => by rw [pow_succ']; rfl

/-- **Level-`k` error bound.** If `u` is the GE response and `‖A‖ < 1`, then
`‖u - u_k‖ ≤ ‖A‖^{k+1} ‖b‖ / (1 - ‖A‖)`. -/
theorem norm_sub_levelK_le {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    ∀ k, ‖u - levelK A b k‖ ≤ ‖A‖ ^ (k + 1) * ‖b‖ / (1 - ‖A‖)
  | 0 => by
    have := norm_sub_le_of_isGE hA h
    simpa [levelK] using this
  | k + 1 => by
    have e : u - levelK A b (k + 1) = A (u - levelK A b k) := by
      rw [levelK_succ, map_sub]
      conv_lhs => rw [h]
      abel
    rw [e]
    have ih := norm_sub_levelK_le hA h k
    have h1 : 0 < 1 - ‖A‖ := by linarith
    calc ‖A (u - levelK A b k)‖ ≤ ‖A‖ * ‖u - levelK A b k‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖A‖ ^ (k + 1) * ‖b‖ / (1 - ‖A‖)) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖A‖ ^ (k + 1 + 1) * ‖b‖ / (1 - ‖A‖) := by ring

/-- **In the contractive case `‖A‖ < 1`, level-`k` outcomes converge to the
rational-expectations response.** -/
theorem tendsto_levelK {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    Tendsto (levelK A b) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun k : ℕ => ‖A‖ ^ (k + 1) * ‖b‖ / (1 - ‖A‖)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA).comp
      (tendsto_add_atTop_nat 1)).mul_const ‖b‖ |>.div_const (1 - ‖A‖)
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
  rw [norm_sub_rev]
  exact norm_sub_levelK_le hA h k

/-- **Invariant functionals grow linearly along level-`k` outcomes.** If a
functional is invariant under the feedback, `φ ∘ A = φ`, then
`φ (u_k) = (k + 1) φ (b)`. When `φ b ≠ 0` no GE response exists
(`map_pe_eq_zero_of_invariant`), so this records non-existence, not a failure
of convergence; see `levelK_not_tendsto_of_isGE` for the latter. -/
theorem levelK_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (h : φ.comp A = φ) (b : E) :
    ∀ k, φ (levelK A b k) = (k + 1) * φ b
  | 0 => by simp [levelK]
  | k + 1 => by
    have h2 : φ (A (levelK A b k)) = φ (levelK A b k) :=
      congrArg (fun ψ : E →L[ℝ] ℝ => ψ (levelK A b k)) h
    rw [levelK_succ, map_add, h2, levelK_invariant φ h b k]
    push_cast; ring

/-- **Without contraction, level-`k` outcomes can diverge even though a GE
response exists.** On `ℝ` with feedback `A = 2` and impulse `b = 1`, the GE
response is `u = -1` (`-1 = 1 + 2 · (-1)`), but `u_k = 2^{k+1} - 1` has no
limit. The GE response has the opposite sign to the impulse: with `‖A‖ > 1`
the equilibrium exists but is not reached by iterated reasoning (not
E-stable), a static miniature of García-Schmidt and Woodford's paradox. -/
theorem levelK_not_tendsto_of_isGE :
    IsGE ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 (-1) ∧
      ∀ L : ℝ, ¬ Tendsto (levelK ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1) atTop (𝓝 L) := by
  have hk : ∀ k : ℕ, levelK ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 k = 2 ^ (k + 1) - 1 := by
    intro k
    induction k with
    | zero => simp [levelK]; norm_num
    | succ k ih =>
      rw [levelK_succ, ih]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  refine ⟨?_, fun L hL => ?_⟩
  · unfold IsGE
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  · have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1))
    rw [funext hk] at hL
    exact not_tendsto_nhds_of_tendsto_atTop ht L hL

end Linear

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E]

omit [CompleteSpace E] [OrderClosedTopology E] in
/-- With aggregate positive feedback (`A` order-preserving) and `b ≥ 0`, level-`k` outcomes rise with `k`. -/
theorem levelK_mono {A : E →L[ℝ] E} (hpos : IsPositive A) {b : E} (hb : 0 ≤ b) (k : ℕ) :
    levelK A b k ≤ levelK A b (k + 1) := by
  rw [levelK_eq_sum, levelK_eq_sum, sum_range_succ _ (k + 1)]
  exact le_add_of_nonneg_right (hpos.pow _ b hb)

/-- **Bounded depth of reasoning dampens GE.** With positive feedback,
`‖A‖ < 1` and `b ≥ 0`, every level-`k` outcome lies between `b` and
the GE response. -/
theorem levelK_le_ge {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b u : E}
    (hb : 0 ≤ b) (h : IsGE A b u) (k : ℕ) : b ≤ levelK A b k ∧ levelK A b k ≤ u := by
  have hs := summable_pow_apply hA b
  have hnn : ∀ n, 0 ≤ (A ^ n) b := fun n => hpos.pow n b hb
  rw [(isGE_iff_eq_tsum hA b u).1 h, levelK_eq_sum]
  refine ⟨?_, hs.sum_le_tsum _ fun n _ => hnn n⟩
  rw [sum_range_succ']
  simpa using sum_nonneg fun n _ => hnn (n + 1)

/-- **Uniform attenuation of the feedback**: the response when agents act as
if the feedback were `θ A` (in the spirit of Gabaix 2020 and Angeletos–Lian
2018; not Gabaix's horizon-dependent discounting). Meaningful when
`‖θ A‖ < 1` (`isGE_attnGE`); otherwise the `tsum` is a junk value. -/
def attnGE (A : E →L[ℝ] E) (θ : ℝ) (b : E) : E := ∑' n : ℕ, ((θ • A) ^ n) b

omit [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
/-- Attenuation preserves contraction: `‖θ A‖ < 1` for `θ ∈ [0, 1]`. -/
theorem norm_smul_lt {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖θ • A‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hθ0]
  calc θ * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
    _ < 1 := by linarith

omit [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
/-- The attenuated response is the GE response under the attenuated feedback
`θ A`. -/
theorem isGE_attnGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (b : E) : IsGE (θ • A) b (attnGE A θ b) :=
  isGE_tsum (norm_smul_lt hA hθ0 hθ1) b

omit [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
/-- No attention to the feedback gives the impulse `b` (the PE effect in the static reading). -/
theorem attnGE_zero (A : E →L[ℝ] E) (b : E) : attnGE A 0 b = b := by
  unfold attnGE
  rw [tsum_eq_single 0 fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [zero_smul, zero_pow (Nat.succ_ne_zero m)]; rfl]
  rfl

omit [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
/-- Full attention to the feedback gives the rational GE response. -/
theorem attnGE_one {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    attnGE A 1 b = u := by
  have := isGE_attnGE hA zero_le_one le_rfl b
  rw [one_smul] at this
  exact isGE_unique hA this h

/-- **Attention to GE feedback amplifies monotonically.** In an ordered
vector space, with
aggregate positive feedback, `‖A‖ < 1` and `b ≥ 0`, the attenuated response
is monotone in the attention parameter `θ ∈ [0, 1]`: it rises
from the impulse `b` (`θ = 0`) to the rational GE response (`θ = 1`). -/
theorem attnGE_mono [PosSMulMono ℝ E] {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b : E} (hb : 0 ≤ b)
    {θ θ' : ℝ} (hθ0 : 0 ≤ θ) (hθθ' : θ ≤ θ') (hθ'1 : θ' ≤ 1) :
    attnGE A θ b ≤ attnGE A θ' b := by
  have hs : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 1 → Summable (fun n : ℕ => ((φ • A) ^ n) b) := fun φ h0 h1 =>
    summable_pow_apply (norm_smul_lt hA h0 h1) b
  have hterm : ∀ (φ : ℝ) (n : ℕ), ((φ • A) ^ n) b = φ ^ n • (A ^ n) b := fun φ n => by
    rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
  refine (hs θ hθ0 (hθθ'.trans hθ'1)).tsum_le_tsum (fun n => ?_) (hs θ' (hθ0.trans hθθ') hθ'1)
  rw [hterm, hterm, ← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hθ0 hθθ' n)) (hpos.pow n b hb)

/-- **Common biases pass through the GE multiplier.** A common bias `c` in every agent's
impulse moves the aggregate GE response by exactly the GE response to `c`
(the same multiplier as fundamentals); with positive feedback, `‖A‖ < 1` and
`c ≥ 0`, that move is at least `c`. -/
theorem bias_amplified {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b c u u' : E}
    (hc : 0 ≤ c) (hu : IsGE A b u) (hu' : IsGE A (b + c) u') :
    IsGE A c (u' - u) ∧ c ≤ u' - u := by
  have hd : IsGE A c (u' - u) := by
    have := isGE_sub hu' hu
    rwa [add_sub_cancel_left] at this
  exact ⟨hd, le_of_isGE hA hpos hc hd⟩

end Order

end PEGE
end Econ
