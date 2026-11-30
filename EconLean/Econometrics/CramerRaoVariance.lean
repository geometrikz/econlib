/-
# The Cramér–Rao bound for the variance of a Gaussian sample with known mean

Lehmann and Casella, *Theory of Point Estimation* (2nd ed., 1998), §2.5; Casella and Berger,
*Statistical Inference* (2002), Thm 7.3.9 and Cor. 7.3.10 (here `τ(σ²) = σ²`).

`n ≥ 1` i.i.d. draws `Xᵢ ∼ N(μ, v)` with `μ` known and `v > 0` the parameter. The Fisher
information of the sample for `v` is `n/(2v²)`.

* `varLR` : the likelihood ratio `dN(μ, w)/dN(μ, v)(x) = √(v/w) exp(−(x − μ)²(1/w − 1/v)/2)`.
* `gaussianReal_var_eq_withDensity` : `N(μ, w)` has density `varLR` w.r.t. `N(μ, v)`.
* `pi_withDensity_of_eq_withDensity`, `integral_pi_of_eq_withDensity` : products of one-dimensional
  changes of measure (general).
* `integral_varLR_sq` : `E_v[L²] = v/√(w(2v − w))` for `0 < w < 2v`.
* `cramerRao_gaussian_variance` : **an estimator of `v` from the sample, unbiased for every
  `v > 0` and in `L²` at the true `v`, has `Var_v(T) ≥ 2v²/n`**. No regularity of `T`.
* `variance_witness_crlb` : for `μ = 0`, `v = 1`, the estimator `n⁻¹Σxᵢ²` is unbiased for every
  `w`, square-integrable, and has variance exactly `2/n`: it attains the bound. (Attainment by
  `n⁻¹Σ(xᵢ − μ)²` at general `(μ, v)` follows by location-scale invariance; not formalized here.)

Fisher information is not defined in Lean; `2v²/n` is written directly. Unbiasedness is assumed
for every `w > 0` (textbook form), although the proof only uses `w ∈ (0, 2v)`.
-/
module

public import EconLean.Econometrics.CramerRaoSample
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Econ.Estimation

open MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal

section General

variable {α : Type*} [MeasurableSpace α]

/-- Products of one-dimensional changes of measure: if `ν = μ.withDensity (ofReal ∘ ℓ)`, then
`νⁿ = μⁿ.withDensity (∏ᵢ ofReal (ℓ xᵢ))`. -/
theorem pi_withDensity_of_eq_withDensity (n : ℕ) {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ℓ : α → ℝ} (hℓ : Measurable ℓ)
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (ℓ x)) :
    Measure.pi (fun _ : Fin n => ν)
      = (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, ENNReal.ofReal (ℓ (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → α => ∏ i, ENNReal.ofReal (ℓ (x i)))
      = fun x => ∏ i, (s i).indicator (fun y => ENNReal.ofReal (ℓ y)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hmeas : ∀ i, Measurable ((s i).indicator (fun y => ENNReal.ofReal (ℓ y))) :=
    fun i => hℓ.ennreal_ofReal.indicator (hs i)
  rw [hind]
  dsimp only
  have hind' : iIndepFun (fun i (x : Fin n → α) => (s i).indicator (fun y => ENNReal.ofReal (ℓ y)) (x i))
      (Measure.pi fun _ : Fin n => μ) :=
    iIndepFun_pi (X := fun i => (s i).indicator (fun y => ENNReal.ofReal (ℓ y)))
      (fun i => (hmeas i).aemeasurable)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin n → α) => (s i).indicator (fun y => ENNReal.ofReal (ℓ y)) (x i))
    hind' (fun i => (hmeas i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hmeas i),
    lintegral_indicator (hs i), hν, withDensity_apply _ (hs i)]

/-- Change of measure for the product: `E_{νⁿ}[F] = E_{μⁿ}[(∏ᵢ ℓ(xᵢ)) F]`. -/
theorem integral_pi_of_eq_withDensity (n : ℕ) {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ℓ : α → ℝ} (hℓ : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (ℓ x)) (F : (Fin n → α) → ℝ) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin n => ν)
      = ∫ x, (∏ i, ℓ (x i)) * F x ∂Measure.pi (fun _ : Fin n => μ) := by
  have hfm : Measurable (fun x : Fin n → α => ∏ i, ENNReal.ofReal (ℓ (x i))) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (hℓ.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [pi_withDensity_of_eq_withDensity n hℓ hν, integral_withDensity_eq_integral_toReal_smul hfm
    (ae_of_all _ fun x => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [smul_eq_mul, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (hℓ0 _)

end General

variable {μ : ℝ} {v w : ℝ≥0}

/-- The likelihood ratio `dN(μ, w)/dN(μ, v)` at `x` (meaningful for `v, w ≠ 0`; at `w = 0` it is the
junk value `0`). -/
noncomputable def varLR (μ : ℝ) (v w : ℝ≥0) (x : ℝ) : ℝ :=
  √(v / w) * Real.exp (-(x - μ) ^ 2 / 2 * (1 / w - 1 / v))

lemma measurable_varLR : Measurable (varLR μ v w) := by unfold varLR; fun_prop

lemma varLR_nonneg (x : ℝ) : 0 ≤ varLR μ v w x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

lemma gaussianPDFReal_var (hv : v ≠ 0) (hw : w ≠ 0) (x : ℝ) :
    gaussianPDFReal μ w x = gaussianPDFReal μ v x * varLR μ v w x := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hw' : (0 : ℝ) < w := lt_of_le_of_ne w.2 (NNReal.coe_ne_zero.mpr hw).symm
  simp only [gaussianPDFReal, varLR]
  have h1 : √(2 * Real.pi * w) = √(2 * Real.pi) * √w := Real.sqrt_mul (by positivity) _
  have h2 : √(2 * Real.pi * v) = √(2 * Real.pi) * √v := Real.sqrt_mul (by positivity) _
  have h3 : √((v : ℝ) / w) = √v / √w := Real.sqrt_div' _ hw'.le
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv'
  have hsw : 0 < √(w : ℝ) := Real.sqrt_pos.mpr hw'
  have hsp : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [h1, h2, h3]
  have he : Real.exp (-(x - μ) ^ 2 / (2 * w))
      = Real.exp (-(x - μ) ^ 2 / (2 * v)) * Real.exp (-(x - μ) ^ 2 / 2 * (1 / w - 1 / v)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [he]
  field_simp

lemma gaussianReal_var_eq_withDensity (hv : v ≠ 0) (hw : w ≠ 0) :
    gaussianReal μ w = (gaussianReal μ v).withDensity (fun x => ENNReal.ofReal (varLR μ v w x)) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hw,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) measurable_varLR.ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_var hv hw]
  exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)

/-- `pdf_v · L²` is a multiple of a centred Gaussian kernel. -/
lemma gaussianPDFReal_mul_varLR_sq (x : ℝ) :
    gaussianPDFReal μ v x * varLR μ v w x ^ 2
      = ((√(2 * Real.pi * v))⁻¹ * (v / w)) *
        Real.exp (-(1 / w - 1 / (2 * v)) * (x - μ) ^ 2) := by
  simp only [gaussianPDFReal, varLR]
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have : Real.exp (-(x - μ) ^ 2 / (2 * v)) * Real.exp (((2 : ℕ) : ℝ) * (-(x - μ) ^ 2 / 2 * (1 / w - 1 / v)))
      = Real.exp (-(1 / w - 1 / (2 * v)) * (x - μ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc _ = (√(2 * Real.pi * v))⁻¹ * (v / w) * (Real.exp (-(x - μ) ^ 2 / (2 * v)) *
        Real.exp (((2 : ℕ) : ℝ) * (-(x - μ) ^ 2 / 2 * (1 / w - 1 / v)))) := by ring
    _ = _ := by rw [this]

lemma integrable_varLR_sq (hv : v ≠ 0) (hw : w ≠ 0) (h2 : (w : ℝ) < 2 * v) :
    Integrable (fun x => varLR μ v w x ^ 2) (gaussianReal μ v) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hw' : (0 : ℝ) < w := lt_of_le_of_ne w.2 (NNReal.coe_ne_zero.mpr hw).symm
  have hb : 0 < 1 / (w : ℝ) - 1 / (2 * v) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hw' h2
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_mul_varLR_sq]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul _

lemma memLp_varLR (hv : v ≠ 0) (hw : w ≠ 0) (h2 : (w : ℝ) < 2 * v) :
    MemLp (varLR μ v w) 2 (gaussianReal μ v) :=
  (memLp_two_iff_integrable_sq measurable_varLR.aestronglyMeasurable).2
    (integrable_varLR_sq hv hw h2)

lemma integral_varLR (hv : v ≠ 0) (hw : w ≠ 0) :
    ∫ x, varLR μ v w x ∂gaussianReal μ v = 1 := by
  have h := integral_withDensity_eq_integral_toReal_smul
    (μ := gaussianReal μ v) (measurable_varLR (μ := μ) (v := v) (w := w)).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))
  rw [← gaussianReal_var_eq_withDensity hv hw] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (varLR_nonneg _)] at h
  exact h.symm

/-- `E_v[L²] = v/√(w(2v − w))` for `0 < w < 2v`. -/
theorem integral_varLR_sq (hv : v ≠ 0) (hw : w ≠ 0) (h2 : (w : ℝ) < 2 * v) :
    ∫ x, varLR μ v w x ^ 2 ∂gaussianReal μ v = v / √(w * (2 * v - w)) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hw' : (0 : ℝ) < w := lt_of_le_of_ne w.2 (NNReal.coe_ne_zero.mpr hw).symm
  have hb : 0 < 1 / (w : ℝ) - 1 / (2 * v) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hw' h2
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, gaussianPDFReal_mul_varLR_sq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-(1 / (w : ℝ) - 1 / (2 * v)) * x ^ 2)) μ,
    integral_gaussian]
  -- both sides are positive; compare squares
  have hL : 0 ≤ (√(2 * Real.pi * v))⁻¹ * (v / w) * √(Real.pi / (1 / w - 1 / (2 * v))) := by positivity
  have hR : 0 ≤ (v : ℝ) / √(w * (2 * v - w)) := by positivity
  refine (sq_eq_sq₀ hL hR).mp ?_
  have hp : 0 < 2 * v - (w : ℝ) := by linarith
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow,
    div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- **Cramér–Rao for the variance of a Gaussian sample with known mean**: an estimator of `v`
from `n ≥ 1` i.i.d. `N(μ, v)` draws, unbiased for every `v > 0` and in `L²` at the true `v`,
has `Var_v(T) ≥ 2v²/n`, the inverse Fisher information. -/
theorem cramerRao_gaussian_variance {n : ℕ} (hn : 0 < n) (hv : v ≠ 0) {T : (Fin n → ℝ) → ℝ}
    (hT : MemLp T 2 (Measure.pi fun _ : Fin n => gaussianReal μ v))
    (hunb : ∀ w : ℝ≥0, w ≠ 0 → ∫ x, T x ∂Measure.pi (fun _ : Fin n => gaussianReal μ w) = w) :
    2 * (v : ℝ) ^ 2 / n ≤ Var[T; Measure.pi fun _ : Fin n => gaussianReal μ v] := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set V := (v : ℝ)
  -- `φ(u) = (v / √(v² − u))ⁿ` has `φ(0) = 1`, `φ'(0) = n/(2v²)`
  set φ : ℝ → ℝ := fun u => (V * (√(V ^ 2 - u))⁻¹) ^ n
  have hsq : √(V ^ 2) = V := Real.sqrt_sq hv'.le
  have hφ0 : φ 0 = 1 := by simp only [φ, sub_zero, hsq]; field_simp; simp
  have hderiv : HasDerivAt φ (n / (2 * V ^ 2)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => V ^ 2 - u) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub (V ^ 2)
    have h2 := h1.sqrt (by simp; positivity)
    have h3 := h2.inv (by simp only [sub_zero, hsq]; exact hv'.ne')
    have h4 := (h3.const_mul V).pow n
    refine h4.congr_deriv ?_
    have hone : V * (fun y => √(V ^ 2 - y))⁻¹ 0 = 1 := by
      simp only [Pi.inv_apply, sub_zero, hsq]; field_simp
    rw [hone, one_pow]
    simp only [sub_zero, hsq]
    field_simp
  have hslope : Tendsto (fun u : ℝ => u⁻¹ * (φ u - 1)) (𝓝[≠] 0) (𝓝 (n / (2 * V ^ 2))) := by
    have := hderiv.tendsto_slope_zero
    simpa only [zero_add, hφ0, smul_eq_mul] using this
  have hu : Tendsto (fun h : ℝ => h ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => h ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact pow_ne_zero 2 hh
  have hlim : Tendsto (fun h : ℝ => h ^ 2 / (φ (h ^ 2) - 1)) (𝓝[≠] 0) (𝓝 (2 * V ^ 2 / n)) := by
    have hc := (hslope.comp hu).inv₀ (by positivity)
    have he : (n / (2 * V ^ 2) : ℝ)⁻¹ = 2 * V ^ 2 / n := by rw [inv_div]
    rw [he] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Function.comp_apply]
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  refine le_of_tendsto hlim ?_
  -- for `0 < |h| < v`, the HCR bound with `w = v + h`
  have hnear : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < V :=
    nhdsWithin_le_nhds ((continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simpa using hv')))
  filter_upwards [self_mem_nhdsWithin, hnear] with h hh hlt
  obtain ⟨hlt1, hlt2⟩ := abs_lt.mp hlt
  set w : ℝ≥0 := ⟨V + h, by linarith⟩
  have hwV : (w : ℝ) = V + h := rfl
  have hw : w ≠ 0 := by
    intro h0; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h0; simp only [hwV, NNReal.coe_zero] at this
    linarith
  have h2 : (w : ℝ) < 2 * v := by rw [hwV]; linarith
  have hK1 : (v : ℝ) / √(w * (2 * v - w)) = V * (√(V ^ 2 - h ^ 2))⁻¹ := by
    rw [hwV, div_eq_mul_inv]; congr 3; ring
  have hKn : ∫ x, (∏ i, varLR μ v w (x i)) ^ 2 ∂Measure.pi (fun _ : Fin n => gaussianReal μ v)
      = φ (h ^ 2) := by
    simp_rw [← Finset.prod_pow]
    rw [integral_fintype_prod_eq_pow (fun y => varLR μ v w y ^ 2), integral_varLR_sq hv hw h2,
      hK1, Fintype.card_fin]
  have hφ1 : 1 < φ (h ^ 2) := by
    have hs0 : 0 < V ^ 2 - h ^ 2 := by nlinarith
    have hs1 : √(V ^ 2 - h ^ 2) < V := by
      conv_rhs => rw [← hsq]
      exact Real.sqrt_lt_sqrt hs0.le (by nlinarith [sq_pos_of_ne_zero hh])
    have hbase : 1 < V * (√(V ^ 2 - h ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div (Real.sqrt_pos.mpr hs0)]; exact hs1
    exact one_lt_pow₀ hbase hn.ne'
  have hLmem : MemLp (fun x : Fin n → ℝ => ∏ i, varLR μ v w (x i)) 2
      (Measure.pi fun _ : Fin n => gaussianReal μ v) := by
    refine (memLp_two_iff_integrable_sq (Finset.measurable_prod _ fun i _ =>
      measurable_varLR.comp (measurable_pi_apply i)).aestronglyMeasurable).2 ?_
    simp_rw [← Finset.prod_pow]
    exact Integrable.fintype_prod (f := fun _ y => varLR μ v w y ^ 2)
      fun _ => integrable_varLR_sq hv hw h2
  have hL1 : ∫ x, ∏ i, varLR μ v w (x i) ∂Measure.pi (fun _ : Fin n => gaussianReal μ v) = 1 := by
    rw [integral_fintype_prod_eq_pow (fun y => varLR μ v w y), integral_varLR hv hw, one_pow]
  have hchange := integral_pi_of_eq_withDensity n measurable_varLR varLR_nonneg
    (gaussianReal_var_eq_withDensity (μ := μ) hv hw) T
  have hb := hcr_of_change_of_measure (θ := V) (h := h) hT hLmem hL1 hKn hφ1 (hunb v hv)
    (hchange.symm.trans ((hunb w hw).trans hwV))
  rw [div_le_iff₀ (by linarith)]
  exact hb

/-- **Non-vacuity and sharpness** (`μ = 0`, `v = 1`): `T(x) = n⁻¹ Σᵢ xᵢ²` is in `L²`, unbiased
for every `w > 0`, and its variance equals the bound `2/n`. -/
theorem variance_witness_crlb {n : ℕ} (hn : 0 < n) :
    MemLp (fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    (∀ w : ℝ≥0, w ≠ 0 →
      ∫ x, (n : ℝ)⁻¹ * ∑ i, x i ^ 2 ∂Measure.pi (fun _ : Fin n => gaussianReal 0 w) = w) ∧
    2 * ((1 : ℝ≥0) : ℝ) ^ 2 / n
      ≤ Var[fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2; Measure.pi fun _ : Fin n => gaussianReal 0 1] ∧
    Var[fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2; Measure.pi fun _ : Fin n => gaussianReal 0 1]
      = 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmem : MemLp (fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    (memLp_finsetSum _ fun i _ => Econ.NormalLinear.memLp_sq_gaussianReal.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)).const_mul _
  have hsq : ∀ w : ℝ≥0, ∫ y, y ^ 2 ∂gaussianReal 0 w = w := by
    intro w
    have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := w)
    rw [variance_eq_sub (X := fun x : ℝ => x) (memLp_id_gaussianReal' 2 (by simp))] at h
    simpa [integral_id_gaussianReal] using h
  have hunb : ∀ w : ℝ≥0, w ≠ 0 →
      ∫ x, (n : ℝ)⁻¹ * ∑ i, x i ^ 2 ∂Measure.pi (fun _ : Fin n => gaussianReal 0 w) = w := by
    intro w _
    have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i ^ 2)
        (Measure.pi fun _ : Fin n => gaussianReal 0 w) := fun i =>
      integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 w) (i := i) (f := fun y : ℝ => y ^ 2)
        (memLp_id_gaussianReal' (μ := 0) (v := w) 2 (by simp)).integrable_sq
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp_rw [fun i => integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 w) (i := i)
      (f := fun y : ℝ => y ^ 2) (by fun_prop), hsq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar : Var[fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2;
      Measure.pi fun _ : Fin n => gaussianReal 0 1] = 2 / n := by
    have hfun : (fun x : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i, x i ^ 2)
        = fun x => (n : ℝ)⁻¹ * (∑ i : Fin n, fun ω : Fin n → ℝ => (fun y : ℝ => y ^ 2) (ω i)) x := by
      funext x; simp [Finset.sum_apply]
    rw [hfun, variance_const_mul, variance_sum_pi (X := fun _ : Fin n => fun y : ℝ => y ^ 2)
      (fun _ => Econ.NormalLinear.memLp_sq_gaussianReal)]
    simp only [Econ.NormalLinear.variance_sq_gaussianReal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨hmem, hunb, ?_, hvar⟩
  exact cramerRao_gaussian_variance hn one_ne_zero hmem hunb

end Econ.Estimation
