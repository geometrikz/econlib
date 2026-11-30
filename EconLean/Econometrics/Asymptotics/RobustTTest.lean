/-
# The heteroskedasticity-robust t-test for scalar OLS

White (1980); Hayashi, *Econometrics* (2000), Prop. 2.3 and §2.4; Wooldridge (2010), §4.2.3.

In the i.i.d. scalar model of `OLSAsymptoticNormal` (`yᵢ = xᵢβ + εᵢ`, no intercept), let
`V̂ₙ = (n⁻¹Σxᵢ²)⁻² · n⁻¹Σeᵢ²xᵢ²` be White's (HC0) estimator of the asymptotic variance of
`√n(β̂ₙ − β)`, with OLS residuals `eᵢ = yᵢ − xᵢβ̂ₙ`, and `tₙ = √n(β̂ₙ − β₀)/√V̂ₙ`.

* `hc0Scalar_consistent` : `V̂ₙ → V = E[x²ε²]/q²` almost surely, `q = E[x²]`.
* `tRobust_tendsto` : under `H₀ : β = β₀`, `tₙ →d q⁻¹Y/√V` with `Y ∼ N(0, Var(xε))`.
* `tRobust_normal` : that limit is `N(0, 1)`, and the two-sided test rejecting when `|tₙ| > a`
  has asymptotic rejection probability `P(|N(0, 1)| > a)`: the robust t-test has the right
  asymptotic size under heteroskedasticity of any form.
* `tRobust_witness` : the heteroskedastic sample of `ols_scalar_witness`.

Everything is proved from Mathlib's strong law and central limit theorem; no limit theorem is
assumed. Besides the hypotheses of `ols_scalar_asymptotic_normal` this needs `E|εx³|`, `E[x⁴]`
finite and `E[x²ε²] > 0`. Some hypotheses are redundant but kept for readability: `E|εx³| < ∞`
follows from `xε ∈ L²` and `E[x⁴] < ∞` (Cauchy–Schwarz), and `E[x²] < ∞` from `E[x⁴] < ∞`.

Scope: i.i.d. data (White 1980, Wooldridge), not Hayashi's ergodic-stationary m.d.s. setting.
"Size" is the pointwise limit of the rejection probability for each data-generating process
in the null. Lean edge case: when `V̂ₙ = 0` (e.g. `n = 0`), `(√0)⁻¹ = 0` makes `tₙ = 0`; this
does not affect any limit since `V̂ₙ → V > 0` a.s.
-/
module

public import EconLean.Econometrics.Asymptotics.OLSAsymptoticNormal
public import EconLean.Econometrics.Asymptotics.TestPower

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

/-- White's HC0 variance estimator for scalar OLS: `(n⁻¹Σxᵢ²)⁻² · n⁻¹Σ eᵢ²xᵢ²`. -/
noncomputable def hc0Scalar (x y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2)⁻¹ ^ 2 *
    ((n : ℝ)⁻¹ * ∑ i ∈ range n, (y i ω - x i ω * olsScalar x y n ω) ^ 2 * x i ω ^ 2)

/-- The robust t statistic `√n (β̂ₙ − β₀) / √V̂ₙ`. -/
noncomputable def tRobust (x y : ℕ → Ω → ℝ) (β₀ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √n * (olsScalar x y n ω - β₀) * (√(hc0Scalar x y n ω))⁻¹

lemma resid_sq_mul_sq (x ε β b : ℝ) :
    (x * β + ε - x * b) ^ 2 * x ^ 2
      = (x * ε) ^ 2 - 2 * (b - β) * (ε * x ^ 3) + (b - β) ^ 2 * x ^ 4 := by ring

/-- Etemadi's strong law for a function of an i.i.d. scalar pair sequence. -/
lemma slln_fun (x ε : ℕ → Ω → ℝ) (hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) P P)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (x 0 ω, ε 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (x i ω, ε i ω)) atTop
      (𝓝 (∫ ω, f (x 0 ω, ε 0 ω) ∂P)) := by
  have := strong_law_ae (μ := P) (fun i ω => f (x i ω, ε i ω)) hint
    (fun i j hij => (hindep.indepFun hij).comp hf hf) (fun i => (hident i).comp hf)
  simpa only [smul_eq_mul] using this

/-- **Strong consistency of the scalar HC0 estimator**: `V̂ₙ → E[x²ε²]/q²` a.s. -/
theorem hc0Scalar_consistent [IsProbabilityMeasure P] (x ε : ℕ → Ω → ℝ) (β : ℝ)
    (hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) P P)
    (hxx : Integrable (fun ω => x 0 ω ^ 2) P) (hq : 0 < ∫ ω, x 0 ω ^ 2 ∂P)
    (hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 P) (hexo : ∫ ω, x 0 ω * ε 0 ω ∂P = 0)
    (hx3 : Integrable (fun ω => ε 0 ω * x 0 ω ^ 3) P) (hx4 : Integrable (fun ω => x 0 ω ^ 4) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => hc0Scalar x (fun i ω => x i ω * β + ε i ω) n ω) atTop
      (𝓝 ((∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P)) := by
  have h1 : Integrable (fun ω => x 0 ω * ε 0 ω) P := hL2.integrable one_le_two
  have h2 : Integrable (fun ω => (x 0 ω * ε 0 ω) ^ 2) P := hL2.integrable_sq
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2) atTop
      (𝓝 (∫ ω, x 0 ω ^ 2 ∂P)) :=
    slln_fun x ε hindep hident (f := fun p => p.1 ^ 2) (by fun_prop) hxx
  have hM : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω * ε i ω) atTop
      (𝓝 (∫ ω, x 0 ω * ε 0 ω ∂P)) :=
    slln_fun x ε hindep hident (f := fun p => p.1 * p.2) (by fun_prop) h1
  have hA : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, (x i ω * ε i ω) ^ 2) atTop
      (𝓝 (∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P)) :=
    slln_fun x ε hindep hident (f := fun p => (p.1 * p.2) ^ 2) (by fun_prop) h2
  have hB : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω * x i ω ^ 3) atTop
      (𝓝 (∫ ω, ε 0 ω * x 0 ω ^ 3 ∂P)) :=
    slln_fun x ε hindep hident (f := fun p => p.2 * p.1 ^ 3) (by fun_prop) hx3
  have hC : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 4) atTop
      (𝓝 (∫ ω, x 0 ω ^ 4 ∂P)) :=
    slln_fun x ε hindep hident (f := fun p => p.1 ^ 4) (by fun_prop) hx4
  filter_upwards [hS, hM, hA, hB, hC] with ω hSω hMω hAω hBω hCω
  rw [hexo] at hMω
  -- `β̂ₙ − β → 0`
  have hd : Tendsto (fun n => olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β) atTop (𝓝 0) := by
    have hratio := hMω.div hSω hq.ne'
    rw [zero_div] at hratio
    refine hratio.congr' ?_
    filter_upwards [hSω.eventually (lt_mem_nhds hq)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h; rw [h, inv_zero, zero_mul] at hn; exact lt_irrefl 0 hn
    have hS0 : ∑ i ∈ range n, x i ω ^ 2 ≠ 0 := by
      intro h; rw [h, mul_zero] at hn; exact lt_irrefl 0 hn
    have hnum : ∑ i ∈ range n, x i ω * (x i ω * β + ε i ω)
        = β * ∑ i ∈ range n, x i ω ^ 2 + ∑ i ∈ range n, x i ω * ε i ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (n : ℝ)⁻¹ * (∑ i ∈ range n, x i ω * ε i ω) / ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2)
      = olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β
    simp only [olsScalar]
    rw [hnum]
    field_simp
    ring
  -- the exact decomposition of the meat
  have hdecomp : ∀ n : ℕ, hc0Scalar x (fun i ω => x i ω * β + ε i ω) n ω
      = ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 2)⁻¹ ^ 2 *
        ((n : ℝ)⁻¹ * ∑ i ∈ range n, (x i ω * ε i ω) ^ 2
          - 2 * (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β) *
            ((n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω * x i ω ^ 3)
          + (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω - β) ^ 2 *
            ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω ^ 4)) := by
    intro n
    simp only [hc0Scalar]
    congr 1
    rw [Finset.sum_congr rfl fun i _ => resid_sq_mul_sq (x i ω) (ε i ω) β
      (olsScalar x (fun i ω => x i ω * β + ε i ω) n ω), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hdecomp]
  have hlim := ((hSω.inv₀ hq.ne').pow 2).mul
    ((hAω.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hd |>.mul hBω)).add ((hd.pow 2).mul hCω))
  simpa using hlim

lemma measurable_olsScalar {x y : ℕ → Ω → ℝ} (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i)) (n : ℕ) : Measurable (fun ω => olsScalar x y n ω) := by
  unfold olsScalar
  exact (Finset.measurable_sum _ fun i _ => (hx i).mul (hy i)).div
    (Finset.measurable_sum _ fun i _ => (hx i).pow_const 2)

lemma measurable_hc0Scalar {x y : ℕ → Ω → ℝ} (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i)) (n : ℕ) : Measurable (fun ω => hc0Scalar x y n ω) := by
  unfold hc0Scalar
  have hb := measurable_olsScalar hx hy n
  exact (((Finset.measurable_sum _ fun i _ => (hx i).pow_const 2).const_mul _).inv.pow_const 2).mul
    ((Finset.measurable_sum _ fun i _ =>
      (((hy i).sub ((hx i).mul hb)).pow_const 2).mul ((hx i).pow_const 2)).const_mul _)

/-- **The robust t statistic converges in distribution** under `H₀ : β = β₀`:
`tₙ →d q⁻¹Y/√V`, `V = E[x²ε²]/q²`, `Y ∼ N(0, Var(xε))`. -/
theorem tRobust_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (x ε : ℕ → Ω → ℝ) (β : ℝ) (hxm : ∀ i, Measurable (x i)) (hεm : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) P P)
    (hxx : Integrable (fun ω => x 0 ω ^ 2) P) (hq : 0 < ∫ ω, x 0 ω ^ 2 ∂P)
    (hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 P) (hexo : ∫ ω, x 0 ω * ε 0 ω ∂P = 0)
    (hx3 : Integrable (fun ω => ε 0 ω * x 0 ω ^ 3) P) (hx4 : Integrable (fun ω => x 0 ω ^ 4) P)
    (hpos : 0 < ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => x 0 ω * ε 0 ω; P]).toNNReal) P') :
    TendstoInDistribution (fun n ω => tRobust x (fun i ω => x i ω * β + ε i ω) β n ω) atTop
      (fun ω => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ * Y ω *
        (√((∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P))⁻¹) (fun _ => P) P' := by
  have hT := ols_scalar_asymptotic_normal x ε β hxm hεm hindep hident hxx hq hL2 hexo hY
  have hV : 0 < (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P := by positivity
  have hym : ∀ i, Measurable (fun ω => x i ω * β + ε i ω) := fun i =>
    ((hxm i).mul_const β).add (hεm i)
  have hVm := measurable_hc0Scalar hxm hym
  have hVp : TendstoInMeasure P (fun n ω => hc0Scalar x (fun i ω => x i ω * β + ε i ω) n ω) atTop
      (fun _ => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hVm n).aestronglyMeasurable)
      (hc0Scalar_consistent x ε β hindep hident hxx hq hL2 hexo hx3 hx4)
  have hcont : ContinuousAt (fun t : ℝ => (√t)⁻¹)
      ((∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P) :=
    (continuousAt_inv₀ (Real.sqrt_pos.mpr hV).ne').comp Real.continuous_sqrt.continuousAt
  have hB := tendstoInMeasure_comp_continuousAt hVp hcont
  have hBm : ∀ n, AEMeasurable
      (fun ω => (√(hc0Scalar x (fun i ω => x i ω * β + ε i ω) n ω))⁻¹) P := fun n =>
    ((hVm n).sqrt.inv).aemeasurable
  exact hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hB hBm

/-- **The robust t-test is asymptotically standard normal**, and the two-sided test rejecting
when `|tₙ| > a` has asymptotic rejection probability `P(|N(0, 1)| > a)` under `H₀`. -/
theorem tRobust_normal [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (x ε : ℕ → Ω → ℝ) (β : ℝ) (hxm : ∀ i, Measurable (x i)) (hεm : ∀ i, Measurable (ε i))
    (hindep : iIndepFun (fun i ω => (x i ω, ε i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) P P)
    (hxx : Integrable (fun ω => x 0 ω ^ 2) P) (hq : 0 < ∫ ω, x 0 ω ^ 2 ∂P)
    (hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 P) (hexo : ∫ ω, x 0 ω * ε 0 ω ∂P = 0)
    (hx3 : Integrable (fun ω => ε 0 ω * x 0 ω ^ 3) P) (hx4 : Integrable (fun ω => x 0 ω ^ 4) P)
    (hpos : 0 < ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => x 0 ω * ε 0 ω; P]).toNNReal) P') :
    P'.map (fun ω => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ * Y ω *
        (√((∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P))⁻¹) = gaussianReal 0 1 ∧
    ∀ a : ℝ, Tendsto
      (fun n => P {ω | a < |tRobust x (fun i ω => x i ω * β + ε i ω) β n ω|}) atTop
      (𝓝 (gaussianReal 0 1 {t | a < |t|})) := by
  have ht := tRobust_tendsto x ε β hxm hεm hindep hident hxx hq hL2 hexo hx3 hx4 hpos hY
  have hvar : Var[fun ω => x 0 ω * ε 0 ω; P] = ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P := by
    rw [variance_eq_sub hL2]
    simp only [Pi.pow_apply, hexo]
    ring
  have hlim : P'.map (fun ω => (∫ ω, x 0 ω ^ 2 ∂P)⁻¹ * Y ω *
      (√((∫ ω, x 0 ω ^ 2 ∂P)⁻¹ ^ 2 * ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P))⁻¹) = gaussianReal 0 1 := by
    set q := ∫ ω, x 0 ω ^ 2 ∂P
    set E := ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂P
    set c := q⁻¹ * (√(q⁻¹ ^ 2 * E))⁻¹
    have hfun : (fun ω => q⁻¹ * Y ω * (√(q⁻¹ ^ 2 * E))⁻¹) = (c * ·) ∘ Y := by
      funext ω; simp only [Function.comp_apply, c]; ring
    have h := gaussianReal_map_const_mul (μ := 0) (v := (Var[fun ω => x 0 ω * ε 0 ω; P]).toNNReal) c
    rw [mul_zero, ← hY.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      hY.aemeasurable] at h
    rw [hfun, h]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hvar,
      Real.coe_toNNReal _ hpos.le, c]
    have hq0 : q ≠ 0 := hq.ne'
    rw [mul_pow, inv_pow (√(q⁻¹ ^ 2 * E)), Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨hlim, fun a => ?_⟩
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := {t : ℝ | a < |t|}) (by simp only [ProbabilityMeasure.coe_mk]; rw [hlim]; exact gaussianReal_frontier_abs a)
  simp only [ProbabilityMeasure.coe_mk, hlim] at key
  refine key.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n)
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  rfl

/-- **Non-vacuity.** In the heteroskedastic i.i.d. sample of `ols_scalar_witness` (`x ∈ {1, 2}`,
`ε = xη`, so `Var(ε | x) = x²`), every hypothesis of `tRobust_normal` holds (in particular
`E[x²ε²] = 17/2 > 0`, which is stated), so the robust t-test of the true `β` has asymptotic size
`P(|N(0, 1)| > a)` for every `a`. -/
theorem tRobust_witness (β : ℝ) :
    let x : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => xCell (ω i)
    let ε : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => xCell (ω i) * ηOf (ω i)
    ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂cellSeq = 17 / 2 ∧
    ∀ a : ℝ, Tendsto
      (fun n => cellSeq {ω | a < |tRobust x (fun i ω => x i ω * β + ε i ω) β n ω|}) atTop
      (𝓝 (gaussianReal 0 1 {t | a < |t|})) := by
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
  have hq : 0 < ∫ ω, x 0 ω ^ 2 ∂cellSeq := by
    rw [(integral_cellSeq (fun j => xCell j ^ 2)).trans (by simp [xCell]; norm_num :
      (xCell 0 ^ 2 + xCell 1 ^ 2 + xCell 2 ^ 2 + xCell 3 ^ 2) / 4 = 5 / 2)]
    norm_num
  have hL2 : MemLp (fun ω => x 0 ω * ε 0 ω) 2 cellSeq :=
    (memLp_two_iff_integrable_sq (f := fun ω => x 0 ω * ε 0 ω)
      (((hxm 0).mul (hεm 0)).aestronglyMeasurable)).2
      (integrable_cellSeq (fun j => (xCell j * (xCell j * ηOf j)) ^ 2))
  have hexo : ∫ ω, x 0 ω * ε 0 ω ∂cellSeq = 0 := by
    refine (integral_cellSeq (fun j => xCell j * (xCell j * ηOf j))).trans ?_
    simp [xCell, ηOf]
  have hx3 : Integrable (fun ω => ε 0 ω * x 0 ω ^ 3) cellSeq :=
    integrable_cellSeq (fun j => xCell j * ηOf j * xCell j ^ 3)
  have hx4 : Integrable (fun ω => x 0 ω ^ 4) cellSeq := integrable_cellSeq (fun j => xCell j ^ 4)
  have hE : ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂cellSeq = 17 / 2 := by
    refine (integral_cellSeq (fun j => (xCell j * (xCell j * ηOf j)) ^ 2)).trans ?_
    simp [xCell, ηOf]; norm_num
  have hpos : 0 < ∫ ω, (x 0 ω * ε 0 ω) ^ 2 ∂cellSeq := by rw [hE]; norm_num
  refine ⟨hE, ?_⟩
  exact (tRobust_normal (P' := gaussianReal 0 (Var[fun ω => x 0 ω * ε 0 ω; cellSeq]).toNNReal)
    x ε β hxm hεm hindep hident hxx hq hL2 hexo hx3 hx4 hpos HasLaw.id).2

end Econ.Asymptotics
