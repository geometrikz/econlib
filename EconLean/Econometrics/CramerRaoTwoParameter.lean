/-
# Cramér–Rao in the two-parameter Gaussian model, and known-mean efficiency at every `(θ, v)`

Lehmann and Casella, *Theory of Point Estimation* (2nd ed., 1998), §2.6 (multiparameter
information inequality; diagonal information for the normal family); Casella and Berger,
*Statistical Inference* (2002), Cor. 7.3.10.

For i.i.d. `Xᵢ ∼ N(θ, v)` with both parameters unknown, the Fisher information matrix is
`diag(n/v, n/(2v²))`. Because it is diagonal, not knowing the other parameter costs nothing:

* `cramerRao_mean_unknown_variance` : an estimator unbiased for `θ` under every `(t, w)`, `w > 0`,
  has `Var ≥ v/n`.
* `cramerRao_variance_unknown_mean` : an estimator unbiased for `v` under every `(t, w)`, `w > 0`,
  has `Var ≥ 2v²/n`.
* `variance_sq_sub_gaussianReal` : `Var_{θ,v}((X − θ)²) = 2v²`.
* `knownMeanVar_efficient` : for every `θ` and `v > 0`, `n⁻¹Σ(xᵢ − θ)²` is in `L²`, unbiased for
  every `w > 0`, and has variance exactly `2v²/n`, the bound of `cramerRao_gaussian_variance`.
* `twoParameter_witness` : the sample mean attains `v/n` in the two-parameter model.

Both corollaries are one-line restrictions of the one-parameter bounds (fix the other parameter
at its true value); for any information matrix this gives `1/I_jj ≤ [I⁻¹]_jj`. That this equals
the full two-parameter bound is because the information matrix is diagonal; the Fisher matrix
itself is not formalized, and sharpness is shown only for the mean (`twoParameter_witness`).
`cramerRao_variance_unknown_mean` has content only for `n ≥ 2` (with one observation and unknown
mean no unbiased estimator of `v` exists; not formalized). `knownMeanVar` uses the true `θ`, so
it is efficient in the known-mean submodel only. For `n ≥ 2` the feasible `s²` has variance
`2v²/(n − 1) > 2v²/n`; cf. `Econ.NormalLinear.variance_ssr_div` with one regressor, stated in the
regression model rather than this product measure (cross-reference, not a formal consequence).
-/
module

public import EconLean.Econometrics.CramerRaoVariance

@[expose] public section

namespace Econ.Estimation

open MeasureTheory ProbabilityTheory NNReal

/-- **Mean, variance unknown.** An estimator of `θ` that is unbiased under every `N(t, w)ⁿ`,
`w > 0`, and in `L²` at the truth, has `Var_{θ,v}(T) ≥ v/n`. -/
theorem cramerRao_mean_unknown_variance {n : ℕ} (hn : 0 < n) {θ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {T : (Fin n → ℝ) → ℝ} (hT : MemLp T 2 (Measure.pi fun _ : Fin n => gaussianReal θ v))
    (hunb : ∀ (t : ℝ) (w : ℝ≥0), w ≠ 0 →
      ∫ x, T x ∂Measure.pi (fun _ : Fin n => gaussianReal t w) = t) :
    (v : ℝ) / n ≤ Var[T; Measure.pi fun _ : Fin n => gaussianReal θ v] :=
  cramerRao_gaussian_sample hn hv hT fun t => hunb t v hv

/-- **Variance, mean unknown.** An estimator of `v` that is unbiased under every `N(t, w)ⁿ`,
`w > 0`, and in `L²` at the truth, has `Var_{θ,v}(T) ≥ 2v²/n`. -/
theorem cramerRao_variance_unknown_mean {n : ℕ} (hn : 0 < n) {θ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {T : (Fin n → ℝ) → ℝ} (hT : MemLp T 2 (Measure.pi fun _ : Fin n => gaussianReal θ v))
    (hunb : ∀ (t : ℝ) (w : ℝ≥0), w ≠ 0 →
      ∫ x, T x ∂Measure.pi (fun _ : Fin n => gaussianReal t w) = w) :
    2 * (v : ℝ) ^ 2 / n ≤ Var[T; Measure.pi fun _ : Fin n => gaussianReal θ v] :=
  cramerRao_gaussian_variance hn hv hT fun w hw => hunb θ w hw

/-- `N(θ, v)` is the law of `θ + √v Z`, `Z ∼ N(0, 1)`. -/
lemma gaussianReal_eq_map_std (θ : ℝ) (v : ℝ≥0) :
    gaussianReal θ v = (gaussianReal 0 1).map (fun z => θ + √(v : ℝ) * z) := by
  rw [show (fun z => θ + √(v : ℝ) * z) = (θ + ·) ∘ (√(v : ℝ) * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · apply NNReal.eq
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

lemma memLp_sq_sub_gaussianReal (θ : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ => (x - θ) ^ 2) 2 (gaussianReal θ v) := by
  rw [gaussianReal_eq_map_std θ v, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  have : ((fun x : ℝ => (x - θ) ^ 2) ∘ fun z => θ + √(v : ℝ) * z) = fun z => (v : ℝ) * z ^ 2 := by
    funext z; simp only [Function.comp_apply]; rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [this]
  exact Econ.NormalLinear.memLp_sq_gaussianReal.const_mul _

/-- `E_{θ,w}[(X − θ)²] = w`. -/
lemma integral_sq_sub_gaussianReal (θ : ℝ) (w : ℝ≥0) :
    ∫ x, (x - θ) ^ 2 ∂gaussianReal θ w = w := by
  have h := variance_fun_id_gaussianReal (μ := θ) (v := w)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gaussianReal] using h

/-- `Var_{θ,v}((X − θ)²) = 2v²`. -/
theorem variance_sq_sub_gaussianReal (θ : ℝ) (v : ℝ≥0) :
    Var[fun x : ℝ => (x - θ) ^ 2; gaussianReal θ v] = 2 * (v : ℝ) ^ 2 := by
  rw [gaussianReal_eq_map_std θ v, variance_map (by fun_prop) (by fun_prop)]
  have : ((fun x : ℝ => (x - θ) ^ 2) ∘ fun z => θ + √(v : ℝ) * z) = fun z => (v : ℝ) * z ^ 2 := by
    funext z; simp only [Function.comp_apply]; rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [this, variance_const_mul, Econ.NormalLinear.variance_sq_gaussianReal]
  ring

/-- The variance estimator with known mean, `n⁻¹ Σᵢ (xᵢ − θ)²`. -/
noncomputable def knownMeanVar (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (x i - θ) ^ 2

/-- **Efficiency at every `(θ, v)`.** `n⁻¹Σ(xᵢ − θ)²` is in `L²`, unbiased for `w` under every
`N(θ, w)ⁿ`, and its variance equals the Cramér–Rao bound `2v²/n`. -/
theorem knownMeanVar_efficient {n : ℕ} (hn : 0 < n) (θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    MemLp (knownMeanVar n θ) 2 (Measure.pi fun _ : Fin n => gaussianReal θ v) ∧
    (∀ w : ℝ≥0, w ≠ 0 →
      ∫ x, knownMeanVar n θ x ∂Measure.pi (fun _ : Fin n => gaussianReal θ w) = w) ∧
    Var[knownMeanVar n θ; Measure.pi fun _ : Fin n => gaussianReal θ v] = 2 * (v : ℝ) ^ 2 / n ∧
    2 * (v : ℝ) ^ 2 / n ≤ Var[knownMeanVar n θ; Measure.pi fun _ : Fin n => gaussianReal θ v] := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmem : MemLp (knownMeanVar n θ) 2 (Measure.pi fun _ : Fin n => gaussianReal θ v) :=
    (memLp_finsetSum _ fun i _ => (memLp_sq_sub_gaussianReal θ v).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal θ v) i)).const_mul _
  have hunb : ∀ w : ℝ≥0, w ≠ 0 →
      ∫ x, knownMeanVar n θ x ∂Measure.pi (fun _ : Fin n => gaussianReal θ w) = w := by
    intro w _
    have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => (x i - θ) ^ 2)
        (Measure.pi fun _ : Fin n => gaussianReal θ w) := fun i =>
      integrable_comp_eval (μ := fun _ : Fin n => gaussianReal θ w) (i := i)
        (f := fun y : ℝ => (y - θ) ^ 2) (MemLp.integrable one_le_two (memLp_sq_sub_gaussianReal θ w))
    simp only [knownMeanVar]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp_rw [fun i => integral_comp_eval (μ := fun _ : Fin n => gaussianReal θ w) (i := i)
      (f := fun y : ℝ => (y - θ) ^ 2) (by fun_prop), integral_sq_sub_gaussianReal]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar : Var[knownMeanVar n θ; Measure.pi fun _ : Fin n => gaussianReal θ v]
      = 2 * (v : ℝ) ^ 2 / n := by
    have hfun : knownMeanVar n θ
        = fun x => (n : ℝ)⁻¹ * (∑ i : Fin n, fun ω : Fin n → ℝ => (fun y : ℝ => (y - θ) ^ 2) (ω i)) x := by
      funext x; simp [knownMeanVar, Finset.sum_apply]
    rw [hfun, variance_const_mul, variance_sum_pi (X := fun _ : Fin n => fun y : ℝ => (y - θ) ^ 2)
      (fun _ => memLp_sq_sub_gaussianReal θ v)]
    simp only [variance_sq_sub_gaussianReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  exact ⟨hmem, hunb, hvar, cramerRao_gaussian_variance hn hv hmem hunb⟩

/-- **Non-vacuity of the two-parameter mean bound.** The sample mean is unbiased for `t` under
every `(t, w)` and attains `v/n` at every `(θ, v)`. -/
theorem twoParameter_witness {n : ℕ} (hn : 0 < n) (θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ (t : ℝ) (w : ℝ≥0), w ≠ 0 →
      ∫ x, sampleMean n x ∂Measure.pi (fun _ : Fin n => gaussianReal t w) = t) ∧
    (v : ℝ) / n ≤ Var[sampleMean n; Measure.pi fun _ : Fin n => gaussianReal θ v] ∧
    Var[sampleMean n; Measure.pi fun _ : Fin n => gaussianReal θ v] = v / n := by
  refine ⟨fun t w hw => (sampleMean_witness (θ := t) hn hw).2.1 t, ?_⟩
  obtain ⟨hmem, -, -, hvar⟩ := sampleMean_witness (θ := θ) hn hv
  exact ⟨cramerRao_mean_unknown_variance hn hv hmem
    (fun t w hw => (sampleMean_witness (θ := t) hn hw).2.1 t), hvar⟩

end Econ.Estimation
