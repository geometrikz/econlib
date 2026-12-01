/-
# Cobb–Douglas from Pareto ideas (a micro-to-macro bridge)

Houthakker (1955), "The Pareto Distribution and the Cobb–Douglas
Production Function in Activity Analysis", REStud 23; Jones (2005),
"The Shape of Production Functions and the Direction of Technical
Change", QJE 120(2); Kortum (1997).

**Micro level.** An *idea* is a Leontief technique: with capital `K` and
labor `L` it produces `min(a K, b L)`. The productivities `a` and `b` of a
random idea are independent Pareto variables:
`P(a ≥ x) = x^{−α}` and `P(b ≥ x) = x^{−β}` for `x ≥ 1`
(`α, β > 0`).

The *global production function* (`globalPF`) is the best of the first
`N` ideas, `G_N(K, L) = max(0, max_{i<N} min(a_i K, b_i L))` (using no idea
produces `0`; the floor is inactive almost surely, since `a_i, b_i ≥ 1`
a.s. by `IsPareto` at `x = 1`).

**Results.**
* `idea_tail`: for `y ≥ max(K, L)`,
  `P(min(a K, b L) ≥ y) = K^α L^β y^{−(α+β)}`: the output distribution of
  a random idea depends on inputs only through the Cobb–Douglas index
  `K^α L^β` (corollary `same_index_same_tail`), although every technique
  is Leontief.
* `none_reach`: with `N` independent ideas, the probability that none
  produces `y` or more is `(1 − K^α L^β y^{−(α+β)})^N`.
* `best_idea_frechet`: for each `(K, L)` and every `z > 0`,
  `P(G_N/F_N < z) → exp(−z^{−(α+β)})` (the CDF of `G_N/F_N` converges to the
  Fréchet CDF on `z > 0`; for `z ≤ 0` both are `0`), where
  `F_N(K, L) = (N K^α L^β)^{1/(α+β)}` (`frechetScale`). The scale is
  Cobb–Douglas with exponents `α/(α+β)`, `β/(α+β)` and constant returns
  (`frechetScale_exponents`, `frechetScale_crs`). (`frechet_limit` is the
  underlying real limit.)
* `globalPF_crs`: pathwise, the global production function has constant
  returns to scale for every `N` and every draw.

The Cobb–Douglas result is distributional and pointwise in `(K, L)`:
pathwise `G_N` is piecewise linear (a max of Leontief functions).

**Deviations.** Pareto lower supports normalized to 1 (Jones's scale
parameters would enter the index); single ideas are used one at a time;
no factor-market equilibrium, so the exponents are not proved to be
factor shares; Jones's local production function and his result on the
direction of technical change are not formalized; the expectation
`E G_N = Γ(1 − 1/(α+β)) F_N` (which needs `α + β > 1`) is not formalized.
In the single-idea results `μ` need not be assumed a probability measure:
`IsPareto` with independence forces `μ univ = 1`. A formal witness that
the hypotheses of `best_idea_frechet` hold together (i.i.d. Pareto pairs
on a product space, e.g. via `paretoMeasure` and `Measure.infinitePi`) is
not constructed here.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section

namespace Econ
namespace ParetoIdeas

open MeasureTheory ProbabilityTheory Filter Topology Real

/-- The Cobb–Douglas index `K^α L^β`. -/
def index (α β K L : ℝ) : ℝ := K ^ α * L ^ β

/-- Output of an idea with productivities `(a, b)`. -/
def out (K L a b : ℝ) : ℝ := min (a * K) (b * L)

theorem rpow_tail {x α y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y / x) ^ (-α) = x ^ α * y ^ (-α) := by
  rw [div_rpow hy.le hx.le, rpow_neg hx.le, div_eq_mul_inv, inv_inv, mul_comm]

section Single

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Pareto tail of a productivity. -/
def IsPareto (μ : Measure Ω) (a : Ω → ℝ) (α : ℝ) : Prop :=
  Measurable a ∧ ∀ x, 1 ≤ x → μ {ω | x ≤ a ω} = ENNReal.ofReal (x ^ (-α))

theorem out_ge_iff {K L a b y : ℝ} (hK : 0 < K) (hL : 0 < L) :
    y ≤ out K L a b ↔ y / K ≤ a ∧ y / L ≤ b := by
  unfold out
  rw [le_min_iff, div_le_iff₀ hK, div_le_iff₀ hL]

/-- **Tail of a random idea's output** is Cobb–Douglas in `(K, L)`. -/
theorem idea_tail {a b : Ω → ℝ} {α β K L y : ℝ} (ha : IsPareto μ a α) (hb : IsPareto μ b β)
    (hind : a ⟂ᵢ[μ] b) (hK : 0 < K) (hL : 0 < L) (hyK : K ≤ y) (hyL : L ≤ y) :
    μ {ω | y ≤ out K L (a ω) (b ω)} =
      ENNReal.ofReal (index α β K L * y ^ (-(α + β))) := by
  have hy : 0 < y := hK.trans_le hyK
  have hset : {ω | y ≤ out K L (a ω) (b ω)} = a ⁻¹' Set.Ici (y / K) ∩ b ⁻¹' Set.Ici (y / L) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    exact out_ge_iff hK hL
  rw [hset, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici]
  have e1 : a ⁻¹' Set.Ici (y / K) = {ω | y / K ≤ a ω} := rfl
  have e2 : b ⁻¹' Set.Ici (y / L) = {ω | y / L ≤ b ω} := rfl
  rw [e1, e2, ha.2 _ ((one_le_div hK).mpr hyK), hb.2 _ ((one_le_div hL).mpr hyL),
    ← ENNReal.ofReal_mul (rpow_nonneg (div_pos hy hK).le _), rpow_tail hK hy, rpow_tail hL hy]
  congr 1
  unfold index
  rw [neg_add, rpow_add hy]
  ring

/-- **Only the index matters**: input pairs with the same `K^α L^β` give
the same output tail. -/
theorem same_index_same_tail {a b : Ω → ℝ} {α β K L K' L' y : ℝ} (ha : IsPareto μ a α)
    (hb : IsPareto μ b β) (hind : a ⟂ᵢ[μ] b) (hK : 0 < K) (hL : 0 < L) (hK' : 0 < K')
    (hL' : 0 < L') (hyK : K ≤ y) (hyL : L ≤ y) (hyK' : K' ≤ y) (hyL' : L' ≤ y)
    (hidx : index α β K L = index α β K' L') :
    μ {ω | y ≤ out K L (a ω) (b ω)} = μ {ω | y ≤ out K' L' (a ω) (b ω)} := by
  rw [idea_tail ha hb hind hK hL hyK hyL, idea_tail ha hb hind hK' hL' hyK' hyL', hidx]

end Single

section Many

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **No idea among `N` reaches `y`**: probability
`(1 − K^α L^β y^{−(α+β)})^N`. -/
theorem none_reach {a b : ℕ → Ω → ℝ} {α β K L y : ℝ}
    (ha : ∀ i, IsPareto μ (a i) α) (hb : ∀ i, IsPareto μ (b i) β)
    (hab : ∀ i, a i ⟂ᵢ[μ] b i) (hiid : iIndepFun (fun i ω => (a i ω, b i ω)) μ)
    (hK : 0 < K) (hL : 0 < L) (hyK : K ≤ y) (hyL : L ≤ y) (N : ℕ) :
    μ {ω | ∀ i ∈ Finset.range N, out K L (a i ω) (b i ω) < y} =
      ENNReal.ofReal ((1 - index α β K L * y ^ (-(α + β))) ^ N) := by
  have hy : 0 < y := hK.trans_le hyK
  set S : Set (ℝ × ℝ) := {p | out K L p.1 p.2 < y} with hS
  have hSm : MeasurableSet S := by
    have : Measurable (fun p : ℝ × ℝ => out K L p.1 p.2) := by
      unfold out; fun_prop
    exact measurableSet_lt this measurable_const
  have hset : {ω | ∀ i ∈ Finset.range N, out K L (a i ω) (b i ω) < y} =
      ⋂ i ∈ Finset.range N, (fun ω => (a i ω, b i ω)) ⁻¹' S := by
    ext ω; simp [hS]
  have hp : ∀ i, μ ((fun ω => (a i ω, b i ω)) ⁻¹' S) =
      ENNReal.ofReal (1 - index α β K L * y ^ (-(α + β))) := by
    intro i
    have hmeas : MeasurableSet {ω | y ≤ out K L (a i ω) (b i ω)} := by
      have : Measurable (fun ω => out K L (a i ω) (b i ω)) := by
        unfold out; have := (ha i).1; have := (hb i).1; fun_prop
      exact measurableSet_le measurable_const this
    have hc : (fun ω => (a i ω, b i ω)) ⁻¹' S = {ω | y ≤ out K L (a i ω) (b i ω)}ᶜ := by
      ext ω; simp [hS, not_le]
    have htail := idea_tail (ha i) (hb i) (hab i) hK hL hyK hyL
    have hle : index α β K L * y ^ (-(α + β)) ≤ 1 := by
      have := prob_le_one (μ := μ) (s := {ω | y ≤ out K L (a i ω) (b i ω)})
      rw [htail] at this
      exact (ENNReal.ofReal_le_one).mp this
    rw [hc, prob_compl_eq_one_sub hmeas, htail, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by unfold index; positivity)]
  rw [hset, hiid.measure_inter_preimage_eq_mul (Finset.range N) (fun i _ => hSm)]
  simp only [hp, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow]
  have hle : index α β K L * y ^ (-(α + β)) ≤ 1 := by
    have := prob_le_one (μ := μ) (s := {ω | y ≤ out K L (a 0 ω) (b 0 ω)})
    rw [idea_tail (ha 0) (hb 0) (hab 0) hK hL hyK hyL] at this
    exact (ENNReal.ofReal_le_one).mp this
  linarith

/-- The global production function: the best of the first `N` ideas
(`0` if none is used). -/
def globalPF (a b : ℕ → Ω → ℝ) (N : ℕ) (K L : ℝ) (ω : Ω) : ℝ :=
  (Finset.range N).fold max 0 (fun i => out K L (a i ω) (b i ω))

omit [IsProbabilityMeasure μ] in
theorem globalPF_lt_iff {a b : ℕ → Ω → ℝ} {N : ℕ} {K L y : ℝ} (hy : 0 < y) (ω : Ω) :
    globalPF a b N K L ω < y ↔ ∀ i ∈ Finset.range N, out K L (a i ω) (b i ω) < y := by
  unfold globalPF
  rw [Finset.fold_max_lt]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

omit [IsProbabilityMeasure μ] in
/-- **Pathwise constant returns** of the global production function. -/
theorem globalPF_crs (a b : ℕ → Ω → ℝ) (N : ℕ) {K L s : ℝ} (hs : 0 < s) (ω : Ω) :
    globalPF a b N (s * K) (s * L) ω = s * globalPF a b N K L ω := by
  unfold globalPF
  have hout : ∀ i, out (s * K) (s * L) (a i ω) (b i ω) = s * out K L (a i ω) (b i ω) := by
    intro i; unfold out
    rw [show a i ω * (s * K) = s * (a i ω * K) by ring,
      show b i ω * (s * L) = s * (b i ω * L) by ring, mul_min_of_nonneg _ _ hs.le]
  simp only [hout]
  induction (Finset.range N) using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.fold_insert hj, Finset.fold_insert hj, ih, mul_max_of_nonneg _ _ hs.le]

end Many

/-- The Fréchet scale `F_N(K, L) = (N K^α L^β)^{1/(α+β)}` of the global
production function (not the production function itself). -/
def frechetScale (α β : ℝ) (N : ℕ) (K L : ℝ) : ℝ := ((N : ℝ) * index α β K L) ^ (1 / (α + β))

/-- **Fréchet limit**: at `y_N = F(K, L) z`, the probability that none of
`N` ideas reaches `y_N` tends to `exp(−z^{−(α+β)})`. -/
theorem frechet_limit {α β K L z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K) (hL : 0 < L)
    (hz : 0 < z) :
    Tendsto (fun N : ℕ =>
      (1 - index α β K L * (frechetScale α β N K L * z) ^ (-(α + β))) ^ N)
      atTop (𝓝 (exp (-(z ^ (-(α + β)))))) := by
  have hθ : 0 < α + β := add_pos hα hβ
  have hc : 0 < index α β K L := by unfold index; positivity
  have key : ∀ N : ℕ, 0 < N →
      (1 - index α β K L * (frechetScale α β N K L * z) ^ (-(α + β))) ^ N =
        (1 + -(z ^ (-(α + β))) / N) ^ N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    congr 1
    unfold frechetScale
    rw [mul_rpow (rpow_nonneg (by positivity) _) hz.le, ← rpow_mul (by positivity),
      show 1 / (α + β) * -(α + β) = -1 by field_simp, rpow_neg_one]
    field_simp
    ring
  refine (Real.tendsto_one_add_div_pow_exp _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (key N hN).symm

/-- The scale is homogeneous of degree one (a property of the scale; the
pathwise statement for the global production function is `globalPF_crs`). -/
theorem frechetScale_crs {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) {K L s : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hs : 0 < s) : frechetScale α β N (s * K) (s * L) = s * frechetScale α β N K L := by
  have hθ : 0 < α + β := add_pos hα hβ
  unfold frechetScale index
  rw [mul_rpow hs.le hK.le, mul_rpow hs.le hL.le]
  have e : (N : ℝ) * (s ^ α * K ^ α * (s ^ β * L ^ β)) = s ^ (α + β) * (N * (K ^ α * L ^ β)) := by
    rw [rpow_add hs]; ring
  rw [e, mul_rpow (by positivity) (by positivity), ← rpow_mul hs.le,
    show (α + β) * (1 / (α + β)) = 1 by field_simp, rpow_one]

/-- **Cobb–Douglas exponents** of the scale:
`F = N^{1/(α+β)} K^{α/(α+β)} L^{β/(α+β)}` (exponents, not proved to be
factor shares). -/
theorem frechetScale_exponents {α β : ℝ} (_hα : 0 < α) (_hβ : 0 < β) (N : ℕ) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) :
    frechetScale α β N K L =
      (N : ℝ) ^ (1 / (α + β)) * K ^ (α / (α + β)) * L ^ (β / (α + β)) := by
  unfold frechetScale index
  rw [mul_rpow (Nat.cast_nonneg _) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul hK.le, ← rpow_mul hL.le]
  ring_nf

/-- **Fréchet limit of the best idea**: for each `(K, L)`, the global
production function normalized by the Cobb–Douglas scale converges in
distribution to Fréchet(`α + β`). -/
theorem best_idea_frechet {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℕ → Ω → ℝ} {α β K L z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ i, IsPareto μ (a i) α) (hb : ∀ i, IsPareto μ (b i) β)
    (hab : ∀ i, a i ⟂ᵢ[μ] b i) (hiid : iIndepFun (fun i ω => (a i ω, b i ω)) μ)
    (hK : 0 < K) (hL : 0 < L) (hz : 0 < z) :
    Tendsto (fun N : ℕ => μ {ω | globalPF a b N K L ω / frechetScale α β N K L < z})
      atTop (𝓝 (ENNReal.ofReal (exp (-(z ^ (-(α + β))))))) := by
  have hθ : 0 < α + β := add_pos hα hβ
  have hc : 0 < index α β K L := by unfold index; positivity
  -- the scale tends to infinity
  have hF : Tendsto (fun N : ℕ => frechetScale α β N K L) atTop atTop := by
    unfold frechetScale
    exact (tendsto_rpow_atTop (by positivity)).comp
      ((tendsto_natCast_atTop_atTop).atTop_mul_const hc)
  have hev : ∀ᶠ N : ℕ in atTop, max K L ≤ frechetScale α β N K L * z ∧ 0 < N := by
    have h1 := (hF.atTop_mul_const hz).eventually_ge_atTop (max K L)
    filter_upwards [h1, eventually_gt_atTop 0] with N h1 h2 using ⟨h1, h2⟩
  refine (ENNReal.tendsto_ofReal (frechet_limit hα hβ hK hL hz)).congr' ?_
  filter_upwards [hev] with N ⟨hmax, hN⟩
  have hFpos : 0 < frechetScale α β N K L := by
    unfold frechetScale; have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  have hy : 0 < frechetScale α β N K L * z := mul_pos hFpos hz
  have hset : {ω | globalPF a b N K L ω / frechetScale α β N K L < z} =
      {ω | ∀ i ∈ Finset.range N, out K L (a i ω) (b i ω) < frechetScale α β N K L * z} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ hFpos, mul_comm z, globalPF_lt_iff hy]
  rw [hset, none_reach ha hb hab hiid hK hL (le_trans (le_max_left _ _) hmax)
    (le_trans (le_max_right _ _) hmax)]

end ParetoIdeas
end Econ

end
