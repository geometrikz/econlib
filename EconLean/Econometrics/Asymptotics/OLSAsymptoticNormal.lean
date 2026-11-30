/-
# Asymptotic normality of OLS from the central limit theorem (one regressor, i.i.d.)

Hayashi, *Econometrics* (2000), Prop. 2.1(b); White (1980); Wooldridge (2010), Thm 4.2.

**The result.** In `yᵢ = xᵢβ + εᵢ` with scalar `xᵢ`, `(xᵢ, εᵢ)` i.i.d. (mutually independent,
identically distributed), `q = E[x²] > 0`, `E[xε] = 0` and `xε ∈ L²`, the OLS estimator
`β̂ₙ = Σxᵢyᵢ / Σxᵢ²` from the first `n` observations satisfies
`√n (β̂ₙ − β) →d (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ Y` with `Y ∼ N(0, Var(xε))`, i.e. `N(0, E[x²ε²]/q²)`
(`ols_scalar_asymptotic_normal`, `ols_scalar_limit_law`). Errors may be heteroskedastic.

Unlike `gmm_asymptotic_normal`, no law of large numbers or CLT is assumed: the strong law
(`strong_law_ae`) gives `n⁻¹Σxᵢ² → q`, Mathlib's central limit theorem
(`tendstoInDistribution_inv_sqrt_mul_sum_sub`) gives `n^{-1/2}Σxᵢεᵢ →d Y`, and Slutsky's theorem
(`TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`) combines them. The
event `Σxᵢ² = 0`, where Mathlib's `β̂ₙ` is a junk value, is eventually excluded almost surely.

`ols_scalar_witness` : a genuine i.i.d. heteroskedastic sample (`x ∈ {1, 2}`, `ε = xη`, Rademacher
`η`) with `q = 5/2`, `Var(xε) = 17/2`, robust asymptotic variance `34/25`, while the classical
`σ²/q` equals `1`.
-/
module

public import EconLean.Econometrics.Asymptotics.HC0Heteroskedastic
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

/-- Scalar OLS (no intercept) from the first `n` observations: `Σxᵢyᵢ / Σxᵢ²`. -/
noncomputable def olsScalar (x y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, x i ω * y i ω) / ∑ i ∈ range n, x i ω ^ 2

/-- The exact identity `√n (β̂ₙ − β) = (n⁻¹Σxᵢ²)⁻¹ (n^{-1/2} Σxᵢεᵢ)` when `n ≠ 0` and `Σxᵢ² ≠ 0`. -/
lemma sqrt_mul_olsScalar_sub (x ε : ℕ → ℝ) (β : ℝ) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (hS0 : ∑ i ∈ range n, x i ^ 2 ≠ 0) :
    √n * ((∑ i ∈ range n, x i * (x i * β + ε i)) / ∑ i ∈ range n, x i ^ 2 - β)
      = ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ^ 2)⁻¹ * ((√n)⁻¹ * ∑ i ∈ range n, x i * ε i) := by
  set S := ∑ i ∈ range n, x i ^ 2
  set M := ∑ i ∈ range n, x i * ε i
  have hnum : ∑ i ∈ range n, x i * (x i * β + ε i) = β * S + M := by
    simp only [S, M]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsqrt : √(n : ℝ) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : (β * S + M) / S - β = M / S := by field_simp; ring
  rw [hnum, h1, mul_inv, inv_inv]
  set r := √(n : ℝ) with hr
  clear_value r
  rw [← hss]
  field_simp

/-- **Asymptotic normality of OLS** (one regressor, i.i.d., heteroskedasticity allowed):
`√n (β̂ₙ − β) →d (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ Y`, `q = E[x²]`, `Y ∼ N(0, Var(xε))`. -/
theorem ols_scalar_asymptotic_normal [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (x ε : ℕ → Ω → ℝ) (β : ℝ) (hxm : ∀ i, Measurable (x i)) (hεm : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) P P)
    (hxx : Integrable (fun ω => x 0 ω ^ 2) P) (hq : 0 < ∫ ω, x 0 ω ^ 2 ∂P)
    (hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 P) (hexo : ∫ ω, x 0 ω * ε 0 ω ∂P = 0)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => x 0 ω * ε 0 ω; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => √n * (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β)) atTop
      (fun ω => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ * Y ω) (fun _ => P) P' := by
  have hmul : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  have hsq : Measurable (fun p : ℝ × ℝ => p.1 ^ 2) := by fun_prop
  -- the CLT for `xᵢεᵢ`
  have hXind : iIndepFun (fun i ω => x i ω * ε i ω) P :=
    hindep.comp (fun _ p => p.1 * p.2) (fun _ => hmul)
  have hXid : ∀ i, IdentDistrib (fun ω => x i ω * ε i ω) (fun ω => x 0 ω * ε 0 ω) P P :=
    fun i => (hident i).comp hmul
  have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => x i ω * ε i ω)
    hY hL2 hXind hXid
  simp only [hexo, mul_zero, sub_zero] at hT
  -- the strong law for `xᵢ²`
  have hSq := strong_law_ae (μ := P) (fun i ω => x i ω ^ 2) hxx
    (fun i j hij => ((hindep.indepFun hij).comp hsq hsq)) (fun i => (hident i).comp hsq)
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Ω → ℝ, A = fun (n : ℕ) (ω : Ω) => ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  have hAae : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 (∫ ω, x 0 ω ^ 2 ∂P)⁻¹) := by
    filter_upwards [hSq] with ω hω
    simp only [smul_eq_mul] at hω
    simp only [hAdef]
    exact hω.inv₀ hq.ne'
  have hAm : ∀ n, AEMeasurable (A n) P := fun n => by
    have : Measurable (A n) := by
      simp only [hAdef]
      exact ((Finset.measurable_sum _ fun i _ => (hxm i).pow_const 2).const_mul _).inv
    exact this.aemeasurable
  have hA : TendstoInMeasure P A atTop (fun _ => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hAm n).aestronglyMeasurable) hAae
  -- Slutsky: `Aₙ Tₙ →d (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ Y`
  have hS := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hA hAm
  -- the remainder vanishes eventually, almost surely
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → Ω → ℝ, D = fun (n : ℕ) (ω : Ω) =>
      √n * (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β)
        - A n ω * ((√n)⁻¹ * ∑ k ∈ range n, x k ω * ε k ω) := ⟨_, rfl⟩
  have hDae : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    filter_upwards [hSq] with ω hω
    simp only [smul_eq_mul] at hω
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2 :=
      hω.eventually (lt_mem_nhds hq)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h; rw [h, inv_zero, zero_mul] at hn; exact lt_irrefl 0 hn
    have hS0 : ∑ i ∈ range n, x i ω ^ 2 ≠ 0 := by
      intro h; rw [h, mul_zero] at hn; exact lt_irrefl 0 hn
    simp only [hDdef, hAdef, olsScalar]
    rw [sqrt_mul_olsScalar_sub (fun i => x i ω) (fun i => ε i ω) β n hn0 hS0, sub_self]
  have hDm : ∀ n, AEMeasurable (D n) P := fun n => by
    have : Measurable (D n) := by
      simp only [hDdef, hAdef, olsScalar]
      have h1 := Finset.measurable_sum (range n) fun i _ =>
        (hxm i).mul (((hxm i).mul_const β).add (hεm i))
      have h2 := Finset.measurable_sum (range n) fun i _ => (hxm i).pow_const 2
      have h3 := Finset.measurable_sum (range n) fun i _ => (hxm i).mul (hεm i)
      exact (((h1.div h2).sub_const β).const_mul _).sub
        ((h2.const_mul _).inv.mul (h3.const_mul _))
    exact this.aemeasurable
  have hD : TendstoInMeasure P D atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable) hDae
  have hfin := hS.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) hD hDm
  simp only [add_zero] at hfin
  have hfun : (fun (n : ℕ) ω => A n ω * ((√n)⁻¹ * ∑ k ∈ range n, x k ω * ε k ω) + D n ω)
      = fun (n : ℕ) ω => √n * (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β) := by
    funext n ω; rw [hDdef]; ring
  rw [hfun] at hfin
  exact hfin

/-- **The limit law**: `(∫ ω, x 0 ω ^ 2 ∂P)⁻¹ Y ∼ N(0, Var(xε)/q²)`, the robust (sandwich) asymptotic variance. -/
theorem ols_scalar_limit_law {Y : Ω' → ℝ} {v : NNReal} (hY : HasLaw Y (gaussianReal 0 v) P')
    (q : ℝ) :
    P'.map (fun ω => q⁻¹ * Y ω) = gaussianReal 0 (.mk ((q⁻¹) ^ 2) (sq_nonneg _) * v) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := v) q⁻¹
  rw [mul_zero, ← hY.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    hY.aemeasurable] at h
  exact h

section Witness

/-- The regressor in each cell: `x ∈ {1, 2}`, each with probability `1/2`. -/
def xCell : Fin 4 → ℝ := ![1, 1, 2, 2]

/-- **Non-vacuity, with heteroskedasticity.** Cells uniform on `Fin 4` (i.i.d. across `i` on
`Measure.infinitePi`), `x ∈ {1, 2}`, Rademacher `η` independent of `x`, `ε = xη` (so
`Var(ε | x) = x²`). Then `q = E[x²] = 5/2`, `Var(xε) = E[x⁴] = 17/2`, and
`√n(β̂ₙ − β) →d (5/2)⁻¹Y` with `Y ∼ N(0, 17/2)`, whose law is `N(0, 34/25)`; the classical
`σ²/q` with `σ² = E[ε²] = 5/2` would give `1`. -/
theorem ols_scalar_witness (β : ℝ) :
    let x : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => xCell (ω i)
    let ε : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => xCell (ω i) * ηOf (ω i)
    ∫ ω, x 0 ω ^ 2 ∂cellSeq = 5 / 2 ∧
    Var[fun ω => x 0 ω * ε 0 ω; cellSeq] = 17 / 2 ∧
    ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 5 / 2 ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => √n * (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β)) atTop
      (fun t => (5 / 2 : ℝ)⁻¹ * t) (fun _ => cellSeq) (gaussianReal 0 (17 / 2)) ∧
    (gaussianReal 0 (17 / 2)).map (fun t => (5 / 2 : ℝ)⁻¹ * t) = gaussianReal 0 (34 / 25) := by
  intro x ε
  have hg : Measurable (fun j : Fin 4 => (xCell j, xCell j * ηOf j)) := Measurable.of_discrete
  have hxm : ∀ i, Measurable (x i) := fun i =>
    (Measurable.of_discrete (f := xCell)).comp (measurable_pi_apply i)
  have hεm : ∀ i, Measurable (ε i) := fun i =>
    (Measurable.of_discrete (f := fun j => xCell j * ηOf j)).comp (measurable_pi_apply i)
  have hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) cellSeq :=
    iIndepFun_infinitePi (P := fun _ : ℕ => cell) fun _ => hg
  have hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω))
      cellSeq cellSeq := fun i => by
    have he : IdentDistrib (fun ω : ℕ → Fin 4 => ω i) (fun ω => ω 0) cellSeq cellSeq :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [map_eval_cellSeq, map_eval_cellSeq]⟩
    exact he.comp hg
  have hxx : Integrable (fun ω => x 0 ω ^ 2) cellSeq := integrable_cellSeq (fun j => xCell j ^ 2)
  have hq : ∫ ω, x 0 ω ^ 2 ∂cellSeq = 5 / 2 := by
    refine (integral_cellSeq (fun j => xCell j ^ 2)).trans ?_
    simp [xCell]; norm_num
  have hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 cellSeq := by
    refine (memLp_two_iff_integrable_sq (f := fun ω => x 0 ω * ε 0 ω)
      (((hxm 0).mul (hεm 0)).aestronglyMeasurable)).2 ?_
    exact integrable_cellSeq (fun j => (xCell j * (xCell j * ηOf j)) ^ 2)
  have hexo : ∫ ω, x 0 ω * ε 0 ω ∂cellSeq = 0 := by
    refine (integral_cellSeq (fun j => xCell j * (xCell j * ηOf j))).trans ?_
    simp [xCell, ηOf]
  have hV : Var[fun ω => x 0 ω * ε 0 ω; cellSeq] = 17 / 2 := by
    rw [variance_eq_sub hL2, hexo]
    have : ∫ ω, ((fun ω => x 0 ω * ε 0 ω) ^ 2) ω ∂cellSeq = 17 / 2 :=
      (integral_cellSeq (fun j => (xCell j * (xCell j * ηOf j)) ^ 2)).trans (by
        simp [xCell, ηOf]; norm_num)
    rw [this]; norm_num
  have hσ : ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 5 / 2 := by
    refine (integral_cellSeq (fun j => (xCell j * ηOf j) ^ 2)).trans ?_
    simp [xCell, ηOf]; norm_num
  have hv : (Var[fun ω => x 0 ω * ε 0 ω; cellSeq]).toNNReal = 17 / 2 := by
    rw [hV]; apply NNReal.eq; rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[fun ω => x 0 ω * ε 0 ω; cellSeq]).toNNReal)
      (gaussianReal 0 (17 / 2)) := by
    rw [hv]; exact HasLaw.id
  refine ⟨hq, hV, hσ, ?_, ?_⟩
  · have h := ols_scalar_asymptotic_normal x ε β hxm hεm hindep hident hxx (by rw [hq]; norm_num)
      hL2 hexo hY
    rw [hq] at h
    exact h
  · have hl := ols_scalar_limit_law (HasLaw.id (μ := gaussianReal 0 (17 / 2))) (5 / 2)
    simp only [id] at hl
    rw [hl]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    norm_num

end Witness

end Econ.Asymptotics
