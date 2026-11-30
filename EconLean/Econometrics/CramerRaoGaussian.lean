/-
# The Cramér–Rao bound for the Gaussian mean, via Hammersley–Chapman–Robbins

Lehmann and Casella, *Theory of Point Estimation* (2nd ed., 1998), §2.5 (the
Hammersley–Chapman–Robbins and information inequalities); Casella and Berger, *Statistical
Inference* (2002), Thm 7.3.9 (here only its special case of unbiased estimators of `θ` itself);
Hayashi (2000), §7.1 (efficiency).

One observation `X ∼ N(θ, v)`, `v > 0`. The likelihood ratio of `N(θ + h, v)` to `N(θ, v)` is
`Lₕ(x) = exp((h(x − θ) − h²/2)/v)`, with `E_θ[Lₕ] = 1` and `E_θ[Lₕ²] = exp(h²/v)`.

* `integral_gaussianReal_shift` : change of measure `E_{θ+h}[f] = E_θ[Lₕ f]`.
* `hcr_gaussian` : **Hammersley–Chapman–Robbins**: if `T ∈ L²(N(θ, v))` is unbiased at `θ` and at
  `θ + h`, then `h² ≤ Var_θ(T) · (exp(h²/v) − 1)`. No differentiability or regularity of `T`
  is assumed; only the two unbiasedness equations.
* `cramerRao_gaussian` : **Cramér–Rao**: an estimator unbiased for every `θ` (and in `L²` at the
  true `θ`) has `Var_θ(T) ≥ v = 1/I(θ)`, the inverse Fisher information (Fisher information is
  not defined in Lean here; `1/I(θ) = v` is informal). Obtained from the HCR bound as `h → 0`,
  since `h²/(exp(h²/v) − 1) → v`; only unbiasedness near `θ` is actually used.
* `cramerRao_witness` : the bound is attained by `T(x) = x`, so `X` is efficient.

Scope: a single observation (equivalently, any one-dimensional Gaussian location model; for `n`
i.i.d. draws apply it to the model of `x̄ ∼ N(θ, v/n)`, which covers estimators that are
functions of `x̄`; the general `n`-sample bound over all estimators, usually obtained via
sufficiency of `x̄` and Rao–Blackwell, is not formalized here).
-/
module

public import EconLean.Econometrics.NoncentralChiSq
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Econ.Estimation

open MeasureTheory ProbabilityTheory Filter Topology NNReal

/-- The likelihood ratio `dN(θ + h, v)/dN(θ, v)` at `x`. -/
noncomputable def gaussLR (θ h : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp ((h * (x - θ) - h ^ 2 / 2) / v)

variable {θ h : ℝ} {v : ℝ≥0}

lemma gaussianPDFReal_shift (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal (θ + h) v x = gaussianPDFReal θ v x * gaussLR θ h v x := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp only [gaussianPDFReal, gaussLR]
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Change of measure**: `E_{θ+h}[f] = E_θ[Lₕ f]`. -/
theorem integral_gaussianReal_shift (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal (θ + h) v = ∫ x, gaussLR θ h v x * f x ∂gaussianReal θ v := by
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  congr 1
  funext x
  simp only [smul_eq_mul, gaussianPDFReal_shift hv]
  ring

lemma gaussLR_eq (hv : v ≠ 0) (x : ℝ) :
    gaussLR θ h v x = Real.exp (h / v * x) * Real.exp (-(h * θ + h ^ 2 / 2) / v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [gaussLR, ← Real.exp_add]
  congr 1
  field_simp
  ring

lemma gaussLR_sq_eq (hv : v ≠ 0) (x : ℝ) :
    gaussLR θ h v x ^ 2 = Real.exp (2 * h / v * x) * Real.exp (-(2 * h * θ + h ^ 2) / v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [gaussLR, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma integrable_gaussLR (hv : v ≠ 0) : Integrable (gaussLR θ h v) (gaussianReal θ v) := by
  have : gaussLR θ h v = fun x => Real.exp (h / v * x) * Real.exp (-(h * θ + h ^ 2 / 2) / v) :=
    funext (gaussLR_eq hv)
  rw [this]
  exact (integrable_exp_mul_gaussianReal _).mul_const _

lemma integrable_gaussLR_sq (hv : v ≠ 0) :
    Integrable (fun x => gaussLR θ h v x ^ 2) (gaussianReal θ v) := by
  have : (fun x => gaussLR θ h v x ^ 2)
      = fun x => Real.exp (2 * h / v * x) * Real.exp (-(2 * h * θ + h ^ 2) / v) :=
    funext (gaussLR_sq_eq hv)
  rw [this]
  exact (integrable_exp_mul_gaussianReal _).mul_const _

lemma memLp_gaussLR (hv : v ≠ 0) : MemLp (gaussLR θ h v) 2 (gaussianReal θ v) :=
  (memLp_two_iff_integrable_sq (by unfold gaussLR; fun_prop)).2 (integrable_gaussLR_sq hv)

/-- `E_θ[Lₕ] = 1`. -/
theorem integral_gaussLR (hv : v ≠ 0) : ∫ x, gaussLR θ h v x ∂gaussianReal θ v = 1 := by
  have := integral_gaussianReal_shift (θ := θ) (h := h) hv (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at this
  exact this.symm

/-- `E_θ[Lₕ²] = exp(h²/v)`. -/
theorem integral_gaussLR_sq (hv : v ≠ 0) :
    ∫ x, gaussLR θ h v x ^ 2 ∂gaussianReal θ v = Real.exp (h ^ 2 / v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp_rw [gaussLR_sq_eq hv]
  rw [integral_mul_const]
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := θ) (v := v)) (2 * h / v)
  simp only [mgf] at hm
  rw [hm, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **Hammersley–Chapman–Robbins bound** for the Gaussian mean: an `L²` estimator unbiased at `θ`
and at `θ + h` has `h² ≤ Var_θ(T) · (exp(h²/v) − 1)`. -/
theorem hcr_gaussian (hv : v ≠ 0) {T : ℝ → ℝ} (hT : MemLp T 2 (gaussianReal θ v))
    (h0 : ∫ x, T x ∂gaussianReal θ v = θ) (hh : ∫ x, T x ∂gaussianReal (θ + h) v = θ + h) :
    h ^ 2 ≤ Var[T; gaussianReal θ v] * (Real.exp (h ^ 2 / v) - 1) := by
  have hTi : Integrable T (gaussianReal θ v) := hT.integrable one_le_two
  have hL := memLp_gaussLR (θ := θ) (h := h) hv
  have hLi := integrable_gaussLR (θ := θ) (h := h) hv
  have hTL : Integrable (fun x => gaussLR θ h v x * T x) (gaussianReal θ v) := hL.integrable_mul hT
  have hf : MemLp (fun x => T x - θ) 2 (gaussianReal θ v) := hT.sub (memLp_const θ)
  have hg : MemLp (fun x => gaussLR θ h v x - 1) 2 (gaussianReal θ v) := hL.sub (memLp_const 1)
  -- the three second moments
  have hA : ∫ x, (T x - θ) ^ 2 ∂gaussianReal θ v = Var[T; gaussianReal θ v] := by
    rw [variance_eq_integral hT.aemeasurable, h0]
  have hB : ∫ x, (T x - θ) * (gaussLR θ h v x - 1) ∂gaussianReal θ v = h := by
    have he : (fun x => (T x - θ) * (gaussLR θ h v x - 1))
        = fun x => (gaussLR θ h v x * T x - T x) - (θ * gaussLR θ h v x - θ) := by
      funext x; ring
    have i1 : Integrable (fun x => gaussLR θ h v x * T x - T x) (gaussianReal θ v) := hTL.sub hTi
    have i2 : Integrable (fun x => θ * gaussLR θ h v x) (gaussianReal θ v) := hLi.const_mul θ
    have i3 : Integrable (fun x => θ * gaussLR θ h v x - θ) (gaussianReal θ v) :=
      i2.sub (integrable_const θ)
    rw [he, integral_sub i1 i3, integral_sub hTL hTi, integral_sub i2 (integrable_const θ),
      integral_const_mul, integral_gaussLR hv, ← integral_gaussianReal_shift hv, hh, h0,
      integral_const, probReal_univ, one_smul]
    ring
  have hC : ∫ x, (gaussLR θ h v x - 1) ^ 2 ∂gaussianReal θ v = Real.exp (h ^ 2 / v) - 1 := by
    have he : (fun x => (gaussLR θ h v x - 1) ^ 2)
        = fun x => (gaussLR θ h v x ^ 2 - 2 * gaussLR θ h v x) + 1 := by
      funext x; ring
    have i2 : Integrable (fun x => 2 * gaussLR θ h v x) (gaussianReal θ v) := hLi.const_mul 2
    have i1 : Integrable (fun x => gaussLR θ h v x ^ 2 - 2 * gaussLR θ h v x) (gaussianReal θ v) :=
      (integrable_gaussLR_sq hv).sub i2
    rw [he, integral_add i1 (integrable_const 1),
      integral_sub (integrable_gaussLR_sq hv) i2, integral_const_mul,
      integral_gaussLR hv, integral_gaussLR_sq hv, integral_const, probReal_univ, one_smul]
    ring
  -- Cauchy–Schwarz via `0 ≤ E[(C f − h g)²]`
  set A := Var[T; gaussianReal θ v]
  set C := Real.exp (h ^ 2 / v) - 1
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have hfg : Integrable (fun x => (T x - θ) * (gaussLR θ h v x - 1)) (gaussianReal θ v) :=
    hf.integrable_mul hg
  have hq : ∫ x, (C * (T x - θ) - h * (gaussLR θ h v x - 1)) ^ 2 ∂gaussianReal θ v
      = C * (C * A - h ^ 2) := by
    have he : (fun x => (C * (T x - θ) - h * (gaussLR θ h v x - 1)) ^ 2)
        = fun x => (C ^ 2 * (T x - θ) ^ 2 - 2 * C * h * ((T x - θ) * (gaussLR θ h v x - 1)))
          + h ^ 2 * (gaussLR θ h v x - 1) ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => C ^ 2 * (T x - θ) ^ 2) (gaussianReal θ v) := hf2.const_mul _
    have i2 : Integrable (fun x => 2 * C * h * ((T x - θ) * (gaussLR θ h v x - 1)))
      (gaussianReal θ v) := hfg.const_mul _
    have i3 : Integrable (fun x => h ^ 2 * (gaussLR θ h v x - 1) ^ 2) (gaussianReal θ v) :=
      hg2.const_mul _
    have i12 : Integrable (fun x => C ^ 2 * (T x - θ) ^ 2
      - 2 * C * h * ((T x - θ) * (gaussLR θ h v x - 1))) (gaussianReal θ v) := i1.sub i2
    rw [he, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hA, hB, hC]
    ring
  have hnn : 0 ≤ C * (C * A - h ^ 2) := hq ▸ integral_nonneg fun x => sq_nonneg _
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [C]
  have hCpos : 0 < C := by
    have : 0 < h ^ 2 / v := div_pos (sq_pos_of_ne_zero hh0)
      (lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm)
    simp only [C]
    linarith [Real.add_one_lt_exp this.ne']
  have := (mul_nonneg_iff_of_pos_left hCpos).mp hnn
  linarith

/-- `h²/(exp(h²/v) − 1) → v` as `h → 0`, `h ≠ 0`. -/
lemma tendsto_hcr_bound (hv : v ≠ 0) :
    Tendsto (fun h : ℝ => h ^ 2 / (Real.exp (h ^ 2 / v) - 1)) (𝓝[≠] 0) (𝓝 (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hexp : Tendsto (fun u : ℝ => u⁻¹ * (Real.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simpa only [zero_add, Real.exp_zero, smul_eq_mul] using this
  have hu : Tendsto (fun h : ℝ => h ^ 2 / v) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => h ^ 2 / v) (𝓝 0) (𝓝 (0 ^ 2 / v)) :=
        ((continuous_pow 2).div_const _).tendsto 0
      rw [zero_pow two_ne_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_ne_zero (pow_ne_zero 2 hh) hv'.ne'
  have hc := ((hexp.comp hu).inv₀ one_ne_zero).const_mul (v : ℝ)
  rw [inv_one, mul_one] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h ^ 2 / v := div_pos (sq_pos_of_ne_zero hh) hv'
  have hE : Real.exp (h ^ 2 / v) - 1 ≠ 0 := by
    linarith [Real.add_one_lt_exp hpos.ne']
  simp only [Function.comp_apply]
  field_simp

/-- **Cramér–Rao for the Gaussian mean**: an estimator unbiased for every `θ`, and in `L²` at the
true `θ`, has variance at least `v`, the inverse Fisher information `1/I(θ)`. -/
theorem cramerRao_gaussian (hv : v ≠ 0) {T : ℝ → ℝ} (hT : MemLp T 2 (gaussianReal θ v))
    (hunb : ∀ t : ℝ, ∫ x, T x ∂gaussianReal t v = t) :
    (v : ℝ) ≤ Var[T; gaussianReal θ v] := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  refine le_of_tendsto (tendsto_hcr_bound hv) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hb := hcr_gaussian (h := h) hv hT (hunb θ) (hunb (θ + h))
  have hC : 0 < Real.exp (h ^ 2 / v) - 1 := by
    have : 0 < h ^ 2 / v := div_pos (sq_pos_of_ne_zero hh) hv'
    linarith [Real.add_one_lt_exp this.ne']
  rw [div_le_iff₀ hC]
  exact hb

/-- **Non-vacuity and sharpness.** `T(x) = x` satisfies every hypothesis, and its variance equals
the bound: the observation itself is an efficient estimator of the mean. -/
theorem cramerRao_witness (hv : v ≠ 0) :
    (v : ℝ) ≤ Var[fun x : ℝ => x; gaussianReal θ v] ∧ Var[fun x : ℝ => x; gaussianReal θ v] = v := by
  refine ⟨cramerRao_gaussian hv ?_ fun t => integral_id_gaussianReal, variance_fun_id_gaussianReal⟩
  exact memLp_id_gaussianReal' (μ := θ) (v := v) 2 (by simp)

end Econ.Estimation
