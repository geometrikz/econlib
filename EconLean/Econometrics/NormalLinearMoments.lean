/-
# The normal linear model: sampling distribution of β̂, unbiasedness of s², and F = t²

Hayashi, *Econometrics* (2000), §1.3–1.4; Greene, *Econometric Analysis*, §4.3 and §5.3.

In the classical normal linear model of `NormalLinear` (`y = Xβ + σε`, `ε ∼ N(0, Iₙ)`,
`XᵀX` invertible):

* `map_olsCoef_sub` : `β̂ − β ∼ N(0, σ²(XᵀX)⁻¹)`.
* `integral_ssr_div` : `E[s²] = σ²`, `s² = SSR/(n − k)`, when `n > k`.
* `fStatNL_rowMat_eq_sq` : for a single restriction `rᵀβ = c` (`R = rᵀ`), the F statistic is the
  square of the t statistic, whenever `rᵀ(XᵀX)⁻¹r ≥ 0`.
* `studentT_sq` : the distributional identity `t(m)² = F(1, m)`, obtained by realising both laws in
  the intercept-only model with `m + 1` observations (`onesDesign`).
* `one_sample_moments_witness` : `n = 3`, intercept only, `β = 0`, `σ = 1`.
-/
module

public import EconLean.Econometrics.NormalLinear
public import EconLean.Econometrics.Asymptotics.OneSidedT

@[expose] public section

namespace Econ.NormalLinear

open MeasureTheory ProbabilityTheory Matrix WithLp Econ.Asymptotics

variable {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (β : Fin k → ℝ) (σ : ℝ)

/-- **The sampling distribution of OLS**: `β̂ − β ∼ N(0, σ²(XᵀX)⁻¹)` in the normal linear
model. -/
theorem map_olsCoef_sub (hX : IsUnit (Xᵀ * X).det) :
    (stdG n).map (fun ω => olsCoef X (yObs X β σ ω) - β)
      = (multivariateGaussian 0 (σ ^ 2 • (Xᵀ * X)⁻¹)).map ofLp := by
  have hlaw : (stdG n).map ofLp
      = (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map ofLp := by
    rw [multivariateGaussian_zero_one]
  have h := map_mulVec_of_gaussian (PiLp.continuous_ofLp 2 _).measurable PosSemidef.one hlaw
    (σ • olsMat X)
  have hcov : σ • olsMat X * (1 : Matrix (Fin n) (Fin n) ℝ) * (σ • olsMat X)ᵀ
      = σ ^ 2 • (Xᵀ * X)⁻¹ := by
    rw [Matrix.mul_one, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      olsMat_mul_transpose hX, sq]
  rw [hcov] at h
  rw [← h]
  congr 1
  funext ω
  rw [olsCoef_yObs β σ hX, add_sub_cancel_left, smul_mulVec]

/-- **Unbiasedness of `s²`**: `E[SSR/(n − k)] = σ²` when `n > k` and `σ ≠ 0`. -/
theorem integral_ssr_div (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) (hnk : k < n) :
    ∫ ω, ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ) ∂(stdG n) = σ ^ 2 := by
  have hm : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hnk).ne'
  have hC : ∫ ω, ssr X (yObs X β σ ω) / σ ^ 2 ∂(stdG n) = ((n - k : ℕ) : ℝ) := by
    have h := integral_map (μ := stdG n) (f := fun x : ℝ => x)
      ((measurable_ssr_yObs (X := X) β σ).div_const (σ ^ 2)).aemeasurable
      aestronglyMeasurable_id
    rw [map_ssr_div β σ hX hσ, integral_chiSq] at h
    exact h.symm
  have heq : (fun ω => ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ))
      = fun ω => (σ ^ 2 / ((n - k : ℕ) : ℝ)) * (ssr X (yObs X β σ ω) / σ ^ 2) := by
    funext ω
    field_simp
  rw [heq, integral_const_mul, hC]
  field_simp

/-- **`F = t²` for a single restriction**: with `R = rᵀ` and `c` the scalar hypothesised value,
the F statistic equals the square of the t statistic whenever `rᵀ(XᵀX)⁻¹r ≥ 0` (true when `XᵀX`
is positive definite, and trivially when it is singular, since then Mathlib's inverse is `0`). -/
theorem fStatNL_rowMat_eq_sq (r : Fin k → ℝ) (c : ℝ) (y : Fin n → ℝ)
    (hv : 0 ≤ r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)) :
    fStatNL X (rowMat r) (fun _ => c) y = tStatNL X r c y ^ 2 := by
  set v := r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) with hvdef
  have hssr : 0 ≤ ssr X y := by
    unfold ssr dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hK : rowMat r * (Xᵀ * X)⁻¹ * (rowMat r)ᵀ = Matrix.of fun _ _ => v :=
    rowMat_mul_mul_transpose r _
  have hd : (rowMat r *ᵥ olsCoef X y - fun _ => c) = fun _ => r ⬝ᵥ olsCoef X y - c := by
    funext i; simp [rowMat, mulVec]
  rw [fStatNL, hK, inv_fin_one_const, hd, tStatNL, div_pow,
    Real.sq_sqrt (mul_nonneg (div_nonneg hssr (Nat.cast_nonneg _)) hv)]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Nat.cast_one, div_one]
  field_simp

section Intercept

/-- The intercept-only design with `m + 1` observations. -/
def onesDesign (m : ℕ) : Matrix (Fin (m + 1)) (Fin 1) ℝ := Matrix.of fun _ _ => 1

lemma onesDesign_gram (m : ℕ) :
    (onesDesign m)ᵀ * onesDesign m = Matrix.of fun _ _ => ((m : ℝ) + 1) := by
  ext i j
  simp [onesDesign, Matrix.mul_apply]

lemma onesDesign_gramInv (m : ℕ) :
    ((onesDesign m)ᵀ * onesDesign m)⁻¹ = Matrix.of fun _ _ => ((m : ℝ) + 1)⁻¹ := by
  rw [onesDesign_gram, inv_fin_one_const]

lemma onesDesign_isUnit (m : ℕ) : IsUnit ((onesDesign m)ᵀ * onesDesign m).det := by
  rw [onesDesign_gram, det_fin_one]
  exact isUnit_iff_ne_zero.mpr (by simp only [Matrix.of_apply]; positivity)

lemma onesDesign_v (m : ℕ) :
    ![(1 : ℝ)] ⬝ᵥ (((onesDesign m)ᵀ * onesDesign m)⁻¹ *ᵥ ![1]) = ((m : ℝ) + 1)⁻¹ := by
  rw [onesDesign_gramInv]; simp [dotProduct, mulVec]

/-- **`t(m)² = F(1, m)`**: the square of a Student t variable with `m` degrees of freedom has the
F distribution with `(1, m)` degrees of freedom. (Proved by realising both laws in the one-sample
normal model with `m + 1` observations and using `F = t²` pointwise.) -/
theorem studentT_sq (m : ℕ) : (studentT m).map (· ^ 2) = fisherF 1 m := by
  set X := onesDesign m
  set r : Fin 1 → ℝ := ![1]
  have hX := onesDesign_isUnit m
  have hv : 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) := by rw [onesDesign_v]; positivity
  have hR : IsUnit (rowMat r * (Xᵀ * X)⁻¹ * (rowMat r)ᵀ).det := by
    rw [rowMat_mul_mul_transpose, det_fin_one]
    exact isUnit_iff_ne_zero.mpr hv.ne'
  have ht := map_tStatNL (X := X) 0 1 hX one_pos r 0 hv (dotProduct_zero r)
  have hF := map_fStatNL (X := X) 0 1 hX one_ne_zero (rowMat r) (fun _ => 0) hR
    (by rw [mulVec_zero]; rfl)
  simp only [Nat.add_sub_cancel] at ht hF
  have htm : Measurable (fun ω => tStatNL X r 0 (yObs X 0 1 ω)) := by
    unfold tStatNL ssr resid olsCoef yObs; fun_prop
  rw [← ht, Measure.map_map (by fun_prop) htm, ← hF]
  congr 1
  funext ω
  exact (fStatNL_rowMat_eq_sq r 0 _ hv.le).symm

/-- **Non-vacuity.** In the one-sample model with `m + 1 = 3` observations, `β = 0`, `σ = 1`:
`β̂ − β ∼ N(0, 1/3)`, `E[s²] = 1`, and `F = t²` for `H₀ : β = 0`. -/
theorem one_sample_moments_witness :
    (stdG 3).map (fun ω => olsCoef (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) - 0)
        = (multivariateGaussian 0 ((1 : ℝ) ^ 2 • Matrix.of fun _ _ => (3 : ℝ)⁻¹)).map ofLp ∧
      ∫ ω, ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / ((3 - 1 : ℕ) : ℝ) ∂(stdG 3) = 1 ∧
      ∀ y : Fin 3 → ℝ, fStatNL (onesDesign 2) (rowMat ![1]) (fun _ => 0) y
        = tStatNL (onesDesign 2) ![1] 0 y ^ 2 := by
  have hX := onesDesign_isUnit 2
  have hinv : ((onesDesign 2)ᵀ * onesDesign 2)⁻¹ = Matrix.of fun _ _ => (3 : ℝ)⁻¹ := by
    rw [onesDesign_gramInv]; norm_num
  refine ⟨?_, ?_, fun y => fStatNL_rowMat_eq_sq _ 0 y ?_⟩
  · have := map_olsCoef_sub (X := onesDesign 2) 0 1 hX
    rwa [hinv] at this
  · simpa using integral_ssr_div (X := onesDesign 2) 0 1 hX one_ne_zero (by norm_num)
  · rw [onesDesign_v]; positivity

end Intercept

end Econ.NormalLinear
