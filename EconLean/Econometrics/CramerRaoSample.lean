/-
# The Cramér–Rao bound for the mean of an i.i.d. Gaussian sample

Lehmann and Casella, *Theory of Point Estimation* (2nd ed., 1998), §2.5; Casella and Berger,
*Statistical Inference* (2002), Thm 7.3.9 and Cor. 7.3.10 (i.i.d. form; special case `τ(θ) = θ`).

`n ≥ 1` i.i.d. draws `Xᵢ ∼ N(θ, v)`, `v > 0`, modelled as `Measure.pi` on `Fin n → ℝ`.
Unlike `CramerRaoGaussian`, the estimator `T` is an arbitrary function of the whole sample.

* `gaussianReal_shift_eq_withDensity` : `N(θ + h, v) = N(θ, v)` with density `Lₕ`.
* `pi_gaussianReal_shift` : the sample law at `θ + h` has density `∏ᵢ Lₕ(xᵢ)` w.r.t. that at `θ`.
* `integral_pi_gaussianReal_shift` : change of measure `E_{θ+h}[F] = E_θ[(∏ᵢ Lₕ(xᵢ)) F]`.
* `hcr_of_change_of_measure` : the Hammersley–Chapman–Robbins argument for an abstract likelihood
  ratio `L ∈ L²` with `E[L] = 1`, `E[L²] = K > 1`.
* `cramerRao_gaussian_sample` : **any estimator unbiased for every `θ`, in `L²` at the true `θ`,
  has `Var_θ(T) ≥ v/n`**, the inverse Fisher information of the sample. No regularity of `T`.
* `sampleMean_witness` : the sample mean is unbiased with variance exactly `v/n`, so it is efficient.
-/
module

public import EconLean.Econometrics.CramerRaoGaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace Econ.Estimation

open MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal

variable {θ h : ℝ} {v : ℝ≥0}

lemma gaussianReal_shift_eq_withDensity (hv : v ≠ 0) :
    gaussianReal (θ + h) v
      = (gaussianReal θ v).withDensity (fun x => ENNReal.ofReal (gaussLR θ h v x)) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold gaussLR; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_shift hv]
  exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)

/-- The likelihood ratio of the sample law at `θ + h` to the one at `θ`. -/
noncomputable def sampleLR (n : ℕ) (θ h : ℝ) (v : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ∏ i, gaussLR θ h v (x i)

lemma measurable_gaussLR : Measurable (gaussLR θ h v) := by unfold gaussLR; fun_prop

lemma gaussLR_nonneg (x : ℝ) : 0 ≤ gaussLR θ h v x := (Real.exp_pos _).le

/-- **The sample law at `θ + h` has density `∏ᵢ Lₕ(xᵢ)`** with respect to the one at `θ`. -/
theorem pi_gaussianReal_shift (n : ℕ) (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin n => gaussianReal (θ + h) v)
      = (Measure.pi fun _ : Fin n => gaussianReal θ v).withDensity
          (fun x => ∏ i, ENNReal.ofReal (gaussLR θ h v (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i, ENNReal.ofReal (gaussLR θ h v (x i)))
      = fun x => ∏ i, (s i).indicator (fun y => ENNReal.ofReal (gaussLR θ h v y)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hmeas : ∀ i, Measurable ((s i).indicator (fun y => ENNReal.ofReal (gaussLR θ h v y))) :=
    fun i => (measurable_gaussLR.ennreal_ofReal).indicator (hs i)
  rw [hind]
  dsimp only
  have hind' : iIndepFun (fun i (x : Fin n → ℝ) =>
      (s i).indicator (fun y => ENNReal.ofReal (gaussLR θ h v y)) (x i))
      (Measure.pi fun _ : Fin n => gaussianReal θ v) :=
    iIndepFun_pi (X := fun i => (s i).indicator (fun y => ENNReal.ofReal (gaussLR θ h v y)))
      (fun i => (hmeas i).aemeasurable)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin n → ℝ) => (s i).indicator (fun y => ENNReal.ofReal (gaussLR θ h v y)) (x i))
    hind' (fun i => (hmeas i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin n => gaussianReal θ v) i).lintegral_comp (hmeas i),
    lintegral_indicator (hs i), gaussianReal_shift_eq_withDensity hv, withDensity_apply _ (hs i)]

/-- **Change of measure for the sample**: `E_{θ+h}[F] = E_θ[(∏ᵢ Lₕ(xᵢ)) F]`. -/
theorem integral_pi_gaussianReal_shift (n : ℕ) (hv : v ≠ 0) (F : (Fin n → ℝ) → ℝ) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin n => gaussianReal (θ + h) v)
      = ∫ x, sampleLR n θ h v x * F x ∂Measure.pi (fun _ : Fin n => gaussianReal θ v) := by
  have hfm : Measurable (fun x : Fin n → ℝ => ∏ i, ENNReal.ofReal (gaussLR θ h v (x i))) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (measurable_gaussLR.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [pi_gaussianReal_shift n hv, integral_withDensity_eq_integral_toReal_smul hfm
    (ae_of_all _ fun x => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [smul_eq_mul, ENNReal.toReal_prod, sampleLR]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (gaussLR_nonneg _)

lemma integrable_sampleLR (n : ℕ) (hv : v ≠ 0) :
    Integrable (sampleLR n θ h v) (Measure.pi fun _ : Fin n => gaussianReal θ v) :=
  Integrable.fintype_prod (f := fun _ => gaussLR θ h v) fun _ => integrable_gaussLR hv

lemma sampleLR_sq (n : ℕ) (x : Fin n → ℝ) :
    sampleLR n θ h v x ^ 2 = ∏ i, gaussLR θ h v (x i) ^ 2 := by
  rw [sampleLR, Finset.prod_pow]

lemma integrable_sampleLR_sq (n : ℕ) (hv : v ≠ 0) :
    Integrable (fun x => sampleLR n θ h v x ^ 2) (Measure.pi fun _ : Fin n => gaussianReal θ v) := by
  simp_rw [sampleLR_sq]
  exact Integrable.fintype_prod (f := fun _ y => gaussLR θ h v y ^ 2)
    fun _ => integrable_gaussLR_sq hv

lemma memLp_sampleLR (n : ℕ) (hv : v ≠ 0) :
    MemLp (sampleLR n θ h v) 2 (Measure.pi fun _ : Fin n => gaussianReal θ v) :=
  (memLp_two_iff_integrable_sq (Finset.measurable_prod _ fun i _ =>
    measurable_gaussLR.comp (measurable_pi_apply i)).aestronglyMeasurable).2
    (integrable_sampleLR_sq n hv)

lemma integral_sampleLR (n : ℕ) (hv : v ≠ 0) :
    ∫ x, sampleLR n θ h v x ∂Measure.pi (fun _ : Fin n => gaussianReal θ v) = 1 := by
  simp only [sampleLR]
  rw [integral_fintype_prod_eq_pow (fun y => gaussLR θ h v y), integral_gaussLR hv, one_pow]

lemma integral_sampleLR_sq (n : ℕ) (hv : v ≠ 0) :
    ∫ x, sampleLR n θ h v x ^ 2 ∂Measure.pi (fun _ : Fin n => gaussianReal θ v)
      = Real.exp (h ^ 2 / v) ^ n := by
  simp_rw [sampleLR_sq]
  rw [integral_fintype_prod_eq_pow (fun y => gaussLR θ h v y ^ 2), integral_gaussLR_sq hv,
    Fintype.card_fin]

/-- **Hammersley–Chapman–Robbins, abstract form.** If `L ∈ L²` with `E[L] = 1`, `E[L²] = K > 1`,
`T ∈ L²` with `E[T] = θ` and `E[L T] = θ + h`, then `h² ≤ Var(T) (K − 1)`. (`K > 1` is a
convenience: `E[L] = 1` forces `K ≥ 1`, and `K = 1` forces `h = 0`.) -/
theorem hcr_of_change_of_measure {α : Type*} [MeasurableSpace α] {N : Measure α}
    [IsProbabilityMeasure N] {T L : α → ℝ} {K : ℝ} (hT : MemLp T 2 N) (hL : MemLp L 2 N)
    (h1 : ∫ x, L x ∂N = 1) (h2 : ∫ x, L x ^ 2 ∂N = K) (hK : 1 < K)
    (h0 : ∫ x, T x ∂N = θ) (hh : ∫ x, L x * T x ∂N = θ + h) :
    h ^ 2 ≤ Var[T; N] * (K - 1) := by
  have hTi : Integrable T N := hT.integrable one_le_two
  have hLi : Integrable L N := hL.integrable one_le_two
  have hTL : Integrable (fun x => L x * T x) N := hL.integrable_mul hT
  have hL2 : Integrable (fun x => L x ^ 2) N := hL.integrable_sq
  have hf : MemLp (fun x => T x - θ) 2 N := hT.sub (memLp_const θ)
  have hg : MemLp (fun x => L x - 1) 2 N := hL.sub (memLp_const 1)
  have hA : ∫ x, (T x - θ) ^ 2 ∂N = Var[T; N] := by
    rw [variance_eq_integral hT.aemeasurable, h0]
  have hB : ∫ x, (T x - θ) * (L x - 1) ∂N = h := by
    have he : (fun x => (T x - θ) * (L x - 1)) = fun x => (L x * T x - T x) - (θ * L x - θ) := by
      funext x; ring
    have i1 : Integrable (fun x => L x * T x - T x) N := hTL.sub hTi
    have i2 : Integrable (fun x => θ * L x) N := hLi.const_mul θ
    have i3 : Integrable (fun x => θ * L x - θ) N := i2.sub (integrable_const θ)
    rw [he, integral_sub i1 i3, integral_sub hTL hTi, integral_sub i2 (integrable_const θ),
      integral_const_mul, h1, hh, h0, integral_const, probReal_univ, one_smul]
    ring
  have hC : ∫ x, (L x - 1) ^ 2 ∂N = K - 1 := by
    have he : (fun x => (L x - 1) ^ 2) = fun x => (L x ^ 2 - 2 * L x) + 1 := by
      funext x; ring
    have i2 : Integrable (fun x => 2 * L x) N := hLi.const_mul 2
    have i1 : Integrable (fun x => L x ^ 2 - 2 * L x) N := hL2.sub i2
    rw [he, integral_add i1 (integrable_const 1), integral_sub hL2 i2, integral_const_mul, h1, h2,
      integral_const, probReal_univ, one_smul]
    ring
  set A := Var[T; N]
  set C := K - 1
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have hfg : Integrable (fun x => (T x - θ) * (L x - 1)) N := hf.integrable_mul hg
  have hq : ∫ x, (C * (T x - θ) - h * (L x - 1)) ^ 2 ∂N = C * (C * A - h ^ 2) := by
    have he : (fun x => (C * (T x - θ) - h * (L x - 1)) ^ 2)
        = fun x => (C ^ 2 * (T x - θ) ^ 2 - 2 * C * h * ((T x - θ) * (L x - 1)))
          + h ^ 2 * (L x - 1) ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => C ^ 2 * (T x - θ) ^ 2) N := hf2.const_mul _
    have i2 : Integrable (fun x => 2 * C * h * ((T x - θ) * (L x - 1))) N := hfg.const_mul _
    have i3 : Integrable (fun x => h ^ 2 * (L x - 1) ^ 2) N := hg2.const_mul _
    have i12 : Integrable (fun x => C ^ 2 * (T x - θ) ^ 2
      - 2 * C * h * ((T x - θ) * (L x - 1))) N := i1.sub i2
    rw [he, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hA, hB, hC]
    ring
  have hnn : 0 ≤ C * (C * A - h ^ 2) := hq ▸ integral_nonneg fun x => sq_nonneg _
  have hCpos : 0 < C := by simp only [C]; linarith
  have := (mul_nonneg_iff_of_pos_left hCpos).mp hnn
  linarith

/-- **Cramér–Rao for the mean of an i.i.d. Gaussian sample**: an estimator `T` of `θ` from
`n ≥ 1` draws, unbiased for every `θ` and in `L²` at the true `θ`, has `Var_θ(T) ≥ v/n`. -/
theorem cramerRao_gaussian_sample {n : ℕ} (hn : 0 < n) (hv : v ≠ 0) {T : (Fin n → ℝ) → ℝ}
    (hT : MemLp T 2 (Measure.pi fun _ : Fin n => gaussianReal θ v))
    (hunb : ∀ t : ℝ, ∫ x, T x ∂Measure.pi (fun _ : Fin n => gaussianReal t v) = t) :
    (v : ℝ) / n ≤ Var[T; Measure.pi fun _ : Fin n => gaussianReal θ v] := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvn : v / (n : ℝ≥0) ≠ 0 := div_ne_zero hv (Nat.cast_ne_zero.mpr hn.ne')
  have hcoe : ((v / (n : ℝ≥0) : ℝ≥0) : ℝ) = v / n := by push_cast; rfl
  have hlim := tendsto_hcr_bound hvn
  rw [hcoe] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hK : Real.exp (h ^ 2 / v) ^ n = Real.exp (h ^ 2 / (v / n)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hpos : 0 < h ^ 2 / (v / n) := div_pos (sq_pos_of_ne_zero hh) (div_pos hv' hn')
  have hK1 : 1 < Real.exp (h ^ 2 / (v / n)) := Real.one_lt_exp_iff.mpr hpos
  have hb := hcr_of_change_of_measure (θ := θ) (h := h) hT (memLp_sampleLR n hv)
    (integral_sampleLR n hv) ((integral_sampleLR_sq n hv).trans hK) hK1 (hunb θ)
    (((integral_pi_gaussianReal_shift n hv T).symm.trans (hunb (θ + h))))
  rw [div_le_iff₀ (by linarith)]
  exact hb

/-- The sample mean. -/
noncomputable def sampleMean (n : ℕ) (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

lemma memLp_eval_gaussian (n : ℕ) (t : ℝ) (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => x i) 2 (Measure.pi fun _ : Fin n => gaussianReal t v) :=
  (memLp_id_gaussianReal' (μ := t) (v := v) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval _ i)

/-- **Non-vacuity and sharpness.** The sample mean satisfies every hypothesis of
`cramerRao_gaussian_sample` and its variance equals the bound `v/n`. -/
theorem sampleMean_witness {n : ℕ} (hn : 0 < n) (hv : v ≠ 0) :
    MemLp (sampleMean n) 2 (Measure.pi fun _ : Fin n => gaussianReal θ v) ∧
    (∀ t : ℝ, ∫ x, sampleMean n x ∂Measure.pi (fun _ : Fin n => gaussianReal t v) = t) ∧
    (v : ℝ) / n ≤ Var[sampleMean n; Measure.pi fun _ : Fin n => gaussianReal θ v] ∧
    Var[sampleMean n; Measure.pi fun _ : Fin n => gaussianReal θ v] = v / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hT : ∀ t : ℝ, MemLp (sampleMean n) 2 (Measure.pi fun _ : Fin n => gaussianReal t v) := by
    intro t
    have : sampleMean n = fun x => (n : ℝ)⁻¹ * ∑ i, x i := by
      funext x; rw [sampleMean, div_eq_inv_mul]
    rw [this]
    exact (memLp_finsetSum _ fun i _ => memLp_eval_gaussian n t i).const_mul _
  have hunb : ∀ t : ℝ, ∫ x, sampleMean n x ∂Measure.pi (fun _ : Fin n => gaussianReal t v) = t := by
    intro t
    simp only [sampleMean]
    rw [integral_div, integral_finsetSum _ fun i _ => (memLp_eval_gaussian n t i).integrable one_le_two]
    simp_rw [fun i => integral_comp_eval (μ := fun _ : Fin n => gaussianReal t v) (i := i)
      (f := fun y : ℝ => y) aestronglyMeasurable_id, integral_id_gaussianReal]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar : Var[sampleMean n; Measure.pi fun _ : Fin n => gaussianReal θ v] = v / n := by
    have hfun : sampleMean n = fun x => (n : ℝ)⁻¹ * (∑ i : Fin n, fun ω : Fin n → ℝ => id (ω i)) x := by
      funext x; simp [sampleMean, Finset.sum_apply, div_eq_inv_mul]
    rw [hfun, variance_const_mul, variance_sum_pi (X := fun _ : Fin n => (id : ℝ → ℝ))
      (fun _ => memLp_id_gaussianReal' 2 (by simp))]
    simp only [variance_id_gaussianReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  exact ⟨hT θ, hunb, cramerRao_gaussian_sample hn hv (hT θ) hunb, hvar⟩

end Econ.Estimation
