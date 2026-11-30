/-
# The normal linear regression model: exact finite-sample distributions

Hayashi, *Econometrics* (2000), §1.4; Greene, *Econometric Analysis*, §5.3;
Davidson and MacKinnon (2004) §4.4.

The **classical normal linear model** `y = Xβ + σε`, with fixed `n × k` design `X` of full column
rank (`XᵀX` invertible), `σ > 0` and `ε ∼ N(0, Iₙ)`. The sample space is `ℝⁿ` (as
`EuclideanSpace`) with the standard Gaussian measure, and `ε(ω) = ω`.

* `olsCoef_yObs`, `resid_yObs`: `β̂ − β = σ A ε` and `e = σ M ε` with `A = (XᵀX)⁻¹Xᵀ` and the residual
  maker `M = I − X(XᵀX)⁻¹Xᵀ`; `M` is symmetric, idempotent, of trace `n − k`, and `AM = 0`.
* `map_ssr_div` : `SSR/σ² ∼ χ²(n − k)`.
* `indepFun_ols_ssr` : `β̂` and `SSR` are independent.
* `map_ols_dot` : `rᵀ(β̂ − β)/(σ √(rᵀ(XᵀX)⁻¹r)) ∼ N(0, 1)`.
* `studentT`, `map_tStatNL` : the t statistic
  `(rᵀβ̂ − rᵀβ)/√(s² rᵀ(XᵀX)⁻¹r)`, `s² = SSR/(n − k)`, has the **Student t distribution with
  `n − k` degrees of freedom**, defined as the law of `Z/√(C/m)` for independent `Z ∼ N(0,1)`,
  `C ∼ χ²(m)`.
* `fisherF`, `map_fStatNL` : the F statistic for `q` linear restrictions `Rβ = c`,
  `[(Rβ̂ − c)ᵀ(R(XᵀX)⁻¹Rᵀ)⁻¹(Rβ̂ − c)/q]/s²`, has the **F distribution with `(q, n − k)` degrees of
  freedom**, the law of `(C₁/q)/(C₂/m)` for independent `C₁ ∼ χ²(q)`, `C₂ ∼ χ²(m)`.
* Degrees of freedom: full column rank forces `k ≤ n` (`le_of_isUnit_gram`). When `n = k` (or
  `q = 0`), `χ²(0)` is the point mass at `0` and `t(0)`, `F(·, 0)` degenerate to the point mass at
  `0` (by `x/0 = 0`), so the theorems are only substantive for `n > k` (and `q ≥ 1`).
* `one_sample_witness` : the one-sample t- and F-tests (`n = 3`, intercept-only design).

General Gaussian tools: `cov_dot_stdGaussian` (covariance of linear functionals of a standard
Gaussian vector), `map_dot_stdGaussian` (their laws) and `indepFun_mulVec_stdGaussian`
(`Aε` and `Bε` are independent when `ABᵀ = 0`).
-/
module

public import EconLean.Econometrics.Asymptotics.ChiSquared
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace Econ.NormalLinear

open MeasureTheory ProbabilityTheory Matrix WithLp Econ.Asymptotics

section Gaussian

variable {n : ℕ}

/-- The standard Gaussian measure on `ℝⁿ`. -/
noncomputable abbrev stdG (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  stdGaussian (EuclideanSpace ℝ (Fin n))

lemma dot_ofLp_eq_inner (a : Fin n → ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    a ⬝ᵥ ofLp ω = inner ℝ (toLp 2 a) ω := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Covariance of two linear functionals of a standard Gaussian vector: `Cov(aᵀε, bᵀε) = aᵀb`. -/
theorem cov_dot_stdGaussian (a b : Fin n → ℝ) :
    cov[fun ω => a ⬝ᵥ ofLp ω, fun ω => b ⬝ᵥ ofLp ω; stdG n] = a ⬝ᵥ b := by
  simp_rw [dot_ofLp_eq_inner]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, ← dot_ofLp_eq_inner]

/-- The law of a linear functional of a standard Gaussian vector: `aᵀε ∼ N(0, aᵀa)`. -/
theorem map_dot_stdGaussian (a : Fin n → ℝ) :
    (stdG n).map (fun ω => a ⬝ᵥ ofLp ω) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  have hG : HasGaussianLaw (fun ω => a ⬝ᵥ ofLp ω) (stdG n) := by
    simp_rw [dot_ofLp_eq_inner]
    exact (IsGaussian.hasGaussianLaw_id (μ := stdG n)).map_fun (innerSL ℝ (toLp 2 a))
  rw [hG.map_eq_gaussianReal]
  congr 1
  · simp_rw [dot_ofLp_eq_inner]
    exact integral_strongDual_stdGaussian (innerSL ℝ (toLp 2 a))
  · rw [← covariance_self (by fun_prop), cov_dot_stdGaussian]

/-- **Uncorrelated linear transforms of a standard Gaussian vector are independent**: if
`A Bᵀ = 0` then `Aε` and `Bε` are independent. -/
theorem indepFun_mulVec_stdGaussian {k m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hAB : A * Bᵀ = 0) :
    IndepFun (fun ω => A *ᵥ ofLp ω) (fun ω => B *ᵥ ofLp ω) (stdG n) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
    ((LinearMap.toContinuousLinearMap A.mulVecLin).prod
      (LinearMap.toContinuousLinearMap B.mulVecLin)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
  have hG : HasGaussianLaw (fun ω => (fun i => (A *ᵥ ofLp ω) i, fun j => (B *ᵥ ofLp ω) j))
      (stdG n) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdG n)).map_of_measurable L L.continuous.measurable
  refine hG.indepFun_of_covariance_eval fun i j => ?_
  simp only [mulVec]
  rw [cov_dot_stdGaussian]
  have := congrFun (congrFun hAB i) j
  simpa [Matrix.mul_apply, dotProduct] using this

lemma map_ofLp_stdG (n : ℕ) :
    (stdG n).map ofLp = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  rw [stdG, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

end Gaussian

section Model

variable {n k : ℕ}

/-- The observed outcomes `y = Xβ + σε` at the sample point `ω` (`ε = ω`). -/
noncomputable def yObs (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ) (σ : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  X *ᵥ β + σ • ofLp ω

/-- The OLS coefficient `β̂ = (XᵀX)⁻¹Xᵀy`. -/
noncomputable def olsCoef (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : Fin k → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The OLS residuals `e = y − Xβ̂`. -/
noncomputable def resid (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - X *ᵥ olsCoef X y

/-- The sum of squared residuals `SSR = eᵀe`. -/
noncomputable def ssr (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : ℝ :=
  resid X y ⬝ᵥ resid X y

/-- `A = (XᵀX)⁻¹Xᵀ`, so that `β̂ = Ay`. -/
noncomputable def olsMat (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ

/-- The residual maker `M = I − X(XᵀX)⁻¹Xᵀ`. -/
noncomputable def residMaker (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - X * olsMat X

variable {X : Matrix (Fin n) (Fin k) ℝ}

lemma gram_transpose (X : Matrix (Fin n) (Fin k) ℝ) : (Xᵀ * X)ᵀ = Xᵀ * X := by
  rw [transpose_mul, transpose_transpose]

lemma gramInv_transpose (X : Matrix (Fin n) (Fin k) ℝ) : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [transpose_nonsing_inv, gram_transpose]

lemma olsMat_mul_self (hX : IsUnit (Xᵀ * X).det) : olsMat X * X = 1 := by
  rw [olsMat, Matrix.mul_assoc, nonsing_inv_mul _ hX]

lemma olsMat_mul_transpose (hX : IsUnit (Xᵀ * X).det) :
    olsMat X * (olsMat X)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [olsMat, transpose_mul, transpose_transpose, gramInv_transpose]
  calc (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹) = (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * X)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Xᵀ * X)⁻¹ := by rw [nonsing_inv_mul _ hX, Matrix.one_mul]

lemma residMaker_transpose (X : Matrix (Fin n) (Fin k) ℝ) : (residMaker X)ᵀ = residMaker X := by
  rw [residMaker, transpose_sub, transpose_one, transpose_mul, olsMat, transpose_mul,
    transpose_transpose, gramInv_transpose, Matrix.mul_assoc]

lemma olsMat_mul_residMaker (hX : IsUnit (Xᵀ * X).det) : olsMat X * residMaker X = 0 := by
  rw [residMaker, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, olsMat_mul_self hX,
    Matrix.one_mul, sub_self]

lemma residMaker_idem (hX : IsUnit (Xᵀ * X).det) : residMaker X * residMaker X = residMaker X := by
  have h : X * olsMat X * (X * olsMat X) = X * olsMat X := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (olsMat X), olsMat_mul_self hX, Matrix.one_mul]
  rw [residMaker, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, sub_self,
    sub_zero]

/-- Full column rank forces `k ≤ n`. -/
lemma le_of_isUnit_gram (hX : IsUnit (Xᵀ * X).det) : k ≤ n := by
  have h1 := rank_of_isUnit (Xᵀ * X) ((Matrix.isUnit_iff_isUnit_det _).mpr hX)
  have h2 := rank_mul_le_right Xᵀ X
  have h3 := rank_le_card_height X
  simp only [Fintype.card_fin] at h1 h3
  omega

lemma trace_residMaker (hX : IsUnit (Xᵀ * X).det) :
    (residMaker X).trace = ((n - k : ℕ) : ℝ) := by
  rw [residMaker, trace_sub, trace_one, trace_mul_comm, olsMat_mul_self hX, trace_one,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (le_of_isUnit_gram hX)]

variable (β : Fin k → ℝ) (σ : ℝ)

lemma olsCoef_yObs (hX : IsUnit (Xᵀ * X).det) (ω : EuclideanSpace ℝ (Fin n)) :
    olsCoef X (yObs X β σ ω) = β + σ • (olsMat X *ᵥ ofLp ω) := by
  rw [olsCoef, yObs, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    show (Xᵀ * X)⁻¹ * Xᵀ * X = olsMat X * X from rfl, olsMat_mul_self hX, one_mulVec,
    mulVec_smul, mulVec_smul, mulVec_mulVec, olsMat]

lemma resid_yObs (hX : IsUnit (Xᵀ * X).det) (ω : EuclideanSpace ℝ (Fin n)) :
    resid X (yObs X β σ ω) = σ • (residMaker X *ᵥ ofLp ω) := by
  rw [resid, olsCoef_yObs β σ hX, residMaker, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul,
    mulVec_mulVec, yObs, smul_sub]
  abel

lemma ssr_yObs (hX : IsUnit (Xᵀ * X).det) (ω : EuclideanSpace ℝ (Fin n)) :
    ssr X (yObs X β σ ω) = σ ^ 2 * (ofLp ω ⬝ᵥ (residMaker X *ᵥ ofLp ω)) := by
  rw [ssr, resid_yObs β σ hX, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, residMaker_transpose, mulVec_mulVec,
    residMaker_idem hX, dotProduct_comm]

/-- **`SSR/σ² ∼ χ²(n − k)`** in the normal linear model. -/
theorem map_ssr_div (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) :
    (stdG n).map (fun ω => ssr X (yObs X β σ ω) / σ ^ 2) = chiSq (n - k) := by
  have hf : (fun ω => ssr X (yObs X β σ ω) / σ ^ 2)
      = (fun z : Fin n → ℝ => z ⬝ᵥ (residMaker X *ᵥ z)) ∘ ofLp := by
    funext ω
    rw [Function.comp_apply, ssr_yObs β σ hX, mul_div_cancel_left₀ _ (pow_ne_zero 2 hσ)]
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_ofLp_stdG]
  exact map_quadForm_idempotent (residMaker_transpose X) (residMaker_idem hX) (trace_residMaker hX)

/-- **`β̂` and `SSR` are independent** in the normal linear model. -/
theorem indepFun_ols_ssr (hX : IsUnit (Xᵀ * X).det) :
    IndepFun (fun ω => olsCoef X (yObs X β σ ω)) (fun ω => ssr X (yObs X β σ ω)) (stdG n) := by
  have h := indepFun_mulVec_stdGaussian (olsMat X) (residMaker X)
    (by rw [residMaker_transpose, olsMat_mul_residMaker hX])
  have h2 := h.comp (φ := fun v => β + σ • v) (ψ := fun w => (σ • w) ⬝ᵥ (σ • w))
    (by fun_prop) (by fun_prop)
  convert h2 using 1
  · funext ω; exact olsCoef_yObs β σ hX ω
  · funext ω; simp only [Function.comp_apply, ssr, resid_yObs β σ hX]

lemma measurable_olsCoef_yObs : Measurable (fun ω => olsCoef X (yObs X β σ ω)) := by
  unfold olsCoef yObs; fun_prop

lemma measurable_ssr_yObs : Measurable (fun ω => ssr X (yObs X β σ ω)) := by
  unfold ssr resid olsCoef yObs; fun_prop

/-- **The standardized linear combination is standard normal**:
`rᵀ(β̂ − β)/(σ √(rᵀ(XᵀX)⁻¹r)) ∼ N(0, 1)`. -/
theorem map_ols_dot (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) (r : Fin k → ℝ)
    (hv : 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)) :
    (stdG n).map (fun ω => (r ⬝ᵥ olsCoef X (yObs X β σ ω) - r ⬝ᵥ β)
      / (σ * Real.sqrt (r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)))) = gaussianReal 0 1 := by
  set v := r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) with hvdef
  set a := (olsMat X)ᵀ *ᵥ r with ha
  have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have haa : a ⬝ᵥ a = v := by
    rw [ha, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
      olsMat_mul_transpose hX, dotProduct_comm]
  have hf : (fun ω => (r ⬝ᵥ olsCoef X (yObs X β σ ω) - r ⬝ᵥ β) / (σ * Real.sqrt v))
      = (· * (Real.sqrt v)⁻¹) ∘ (fun ω => a ⬝ᵥ ofLp ω) := by
    funext ω
    have hra : r ⬝ᵥ (olsMat X *ᵥ ofLp ω) = a ⬝ᵥ ofLp ω := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [Function.comp_apply, olsCoef_yObs β σ hX, dotProduct_add, dotProduct_smul, smul_eq_mul,
      add_sub_cancel_left, hra]
    field_simp
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_dot_stdGaussian,
    gaussianReal_map_mul_const, haa, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, NNReal.coe_one, inv_pow,
    Real.sq_sqrt hv.le]
  exact inv_mul_cancel₀ hv.ne'

/-- The **Student t distribution** with `m` degrees of freedom: the law of `Z/√(C/m)` for
independent `Z ∼ N(0, 1)` and `C ∼ χ²(m)`. -/
noncomputable def studentT (m : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSq m)).map (fun p => p.1 / Real.sqrt (p.2 / m))

instance (m : ℕ) : IsProbabilityMeasure (studentT m) := by
  unfold studentT; infer_instance

/-- The t statistic for `H₀ : rᵀβ = c`: `(rᵀβ̂ − c)/√(s² rᵀ(XᵀX)⁻¹r)` with `s² = SSR/(n − k)`. -/
noncomputable def tStatNL (X : Matrix (Fin n) (Fin k) ℝ) (r : Fin k → ℝ) (c : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (r ⬝ᵥ olsCoef X y - c) / Real.sqrt (ssr X y / ((n - k : ℕ) : ℝ) * (r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)))

/-- **The exact t distribution**: in the normal linear model with full column rank and `σ > 0`,
under `H₀ : rᵀβ = c` with `r ≠ 0` (so `rᵀ(XᵀX)⁻¹r > 0`), the t statistic has the Student t
distribution with `n − k` degrees of freedom. -/
theorem map_tStatNL (hX : IsUnit (Xᵀ * X).det) (hσ : 0 < σ) (r : Fin k → ℝ) (c : ℝ)
    (hv : 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)) (hnull : r ⬝ᵥ β = c) :
    (stdG n).map (fun ω => tStatNL X r c (yObs X β σ ω)) = studentT (n - k) := by
  set v := r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) with hvdef
  set m : ℝ := ((n - k : ℕ) : ℝ) with hm
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun ω =>
    (r ⬝ᵥ olsCoef X (yObs X β σ ω) - r ⬝ᵥ β) / (σ * Real.sqrt v)
  let C : EuclideanSpace ℝ (Fin n) → ℝ := fun ω => ssr X (yObs X β σ ω) / σ ^ 2
  have hsv : 0 < σ * Real.sqrt v := mul_pos hσ (Real.sqrt_pos.mpr hv)
  have hpt : ∀ ω, tStatNL X r c (yObs X β σ ω) = Z ω / Real.sqrt (C ω / m) := by
    intro ω
    have h1 : ssr X (yObs X β σ ω) / m * v = (σ * Real.sqrt v) ^ 2 * (C ω / m) := by
      simp only [C]
      rw [mul_pow, Real.sq_sqrt hv.le]
      field_simp
    rw [tStatNL, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsv.le, ← hnull]
    simp only [Z]
    rw [mul_comm (σ * Real.sqrt v), ← div_div, div_right_comm]
  have hZm : Measurable Z := by
    have := measurable_olsCoef_yObs (X := X) β σ
    exact (by fun_prop : Measurable fun b : Fin k → ℝ =>
      (r ⬝ᵥ b - r ⬝ᵥ β) / (σ * Real.sqrt v)).comp this
  have hCm : Measurable C := (measurable_ssr_yObs (X := X) β σ).div_const _
  have hind : IndepFun Z C (stdG n) :=
    (indepFun_ols_ssr β σ hX).comp
      (φ := fun b => (r ⬝ᵥ b - r ⬝ᵥ β) / (σ * Real.sqrt v)) (ψ := fun t => t / σ ^ 2)
      (by fun_prop) (by fun_prop)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hCm.aemeasurable).mp hind
  rw [map_ols_dot β σ hX hσ.ne' r hv, map_ssr_div β σ hX hσ.ne'] at hjoint
  have hfun : (fun ω => tStatNL X r c (yObs X β σ ω))
      = (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / m)) ∘ (fun ω => (Z ω, C ω)) := by
    funext ω; exact hpt ω
  rw [hfun, ← Measure.map_map (by fun_prop) (hZm.prodMk hCm), hjoint, studentT]

/-- The **F distribution** with `(q, m)` degrees of freedom: the law of `(C₁/q)/(C₂/m)` for
independent `C₁ ∼ χ²(q)` and `C₂ ∼ χ²(m)`. -/
noncomputable def fisherF (q m : ℕ) : Measure ℝ :=
  ((chiSq q).prod (chiSq m)).map (fun p => (p.1 / q) / (p.2 / m))

instance (q m : ℕ) : IsProbabilityMeasure (fisherF q m) := by
  unfold fisherF; infer_instance

/-- The F statistic for `H₀ : Rβ = c` with `q` restrictions:
`[(Rβ̂ − c)ᵀ (R(XᵀX)⁻¹Rᵀ)⁻¹ (Rβ̂ − c)/q] / s²`, `s² = SSR/(n − k)`. -/
noncomputable def fStatNL {q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin q) (Fin k) ℝ)
    (c : Fin q → ℝ) (y : Fin n → ℝ) : ℝ :=
  ((R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c)) / q)
    / (ssr X y / ((n - k : ℕ) : ℝ))

/-- **The exact F distribution**: in the normal linear model with full column rank and `σ ≠ 0`,
under `H₀ : Rβ = c` with `R(XᵀX)⁻¹Rᵀ` invertible, the F statistic has the F distribution with
`(q, n − k)` degrees of freedom. -/
theorem map_fStatNL {q : ℕ} (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0)
    (R : Matrix (Fin q) (Fin k) ℝ) (c : Fin q → ℝ) (hR : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det)
    (hnull : R *ᵥ β = c) :
    (stdG n).map (fun ω => fStatNL X R c (yObs X β σ ω)) = fisherF q (n - k) := by
  set K := R * (Xᵀ * X)⁻¹ * Rᵀ with hK
  set W := K⁻¹ with hW
  set B := R * olsMat X with hB
  have hBB : B * Bᵀ = K := by
    rw [hB, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (olsMat X),
      olsMat_mul_transpose hX, hK, Matrix.mul_assoc]
  have hKt : Kᵀ = K := by
    rw [hK, transpose_mul, transpose_mul, transpose_transpose, gramInv_transpose,
      Matrix.mul_assoc]
  have hWt : Wᵀ = W := by rw [hW, transpose_nonsing_inv, hKt]
  have hdiff : ∀ ω, R *ᵥ olsCoef X (yObs X β σ ω) - c = σ • (B *ᵥ ofLp ω) := by
    intro ω
    rw [olsCoef_yObs β σ hX, mulVec_add, mulVec_smul, hnull, add_sub_cancel_left, hB,
      mulVec_mulVec]
  clear_value B
  set Q := Bᵀ * W * B with hQ
  have hQt : Qᵀ = Q := by
    rw [hQ, transpose_mul, transpose_mul, transpose_transpose, hWt, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc Bᵀ * W * B * (Bᵀ * W * B) = Bᵀ * W * (B * Bᵀ) * W * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᵀ * W * B := by
          rw [hBB, Matrix.mul_assoc Bᵀ W K, hW, nonsing_inv_mul _ hR, Matrix.mul_one]
  have hQtr : Q.trace = (q : ℝ) := by
    rw [hQ, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hBB, hW, nonsing_inv_mul _ hR,
      trace_one, Fintype.card_fin]
  let N : EuclideanSpace ℝ (Fin n) → ℝ := fun ω =>
    (R *ᵥ olsCoef X (yObs X β σ ω) - c) ⬝ᵥ (W *ᵥ (R *ᵥ olsCoef X (yObs X β σ ω) - c)) / σ ^ 2
  let C : EuclideanSpace ℝ (Fin n) → ℝ := fun ω => ssr X (yObs X β σ ω) / σ ^ 2
  have hNq : ∀ ω, N ω = ofLp ω ⬝ᵥ (Q *ᵥ ofLp ω) := by
    intro ω
    simp only [N]
    rw [hdiff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hσ), hQ, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec (ofLp ω) Bᵀ, ← mulVec_transpose, transpose_transpose]
  have hs2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hpt : ∀ ω, fStatNL X R c (yObs X β σ ω) = (N ω / q) / (C ω / ((n - k : ℕ) : ℝ)) := by
    intro ω
    simp only [fStatNL, N, C]
    rw [div_right_comm _ (σ ^ 2) (q : ℝ), div_right_comm (ssr X (yObs X β σ ω)) (σ ^ 2),
      div_div_div_cancel_right₀ hs2]
  have hNm : Measurable N := by
    have := measurable_olsCoef_yObs (X := X) β σ
    exact (by fun_prop : Measurable fun b : Fin k → ℝ =>
      (R *ᵥ b - c) ⬝ᵥ (W *ᵥ (R *ᵥ b - c)) / σ ^ 2).comp this
  have hCm : Measurable C := (measurable_ssr_yObs (X := X) β σ).div_const _
  have hind : IndepFun N C (stdG n) :=
    (indepFun_ols_ssr β σ hX).comp
      (φ := fun b => (R *ᵥ b - c) ⬝ᵥ (W *ᵥ (R *ᵥ b - c)) / σ ^ 2) (ψ := fun t => t / σ ^ 2)
      (by fun_prop) (by fun_prop)
  have hNlaw : (stdG n).map N = chiSq q := by
    have hf : N = (fun z : Fin n → ℝ => z ⬝ᵥ (Q *ᵥ z)) ∘ ofLp := funext hNq
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_ofLp_stdG]
    exact map_quadForm_idempotent hQt hQQ hQtr
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hNm.aemeasurable hCm.aemeasurable).mp hind
  rw [hNlaw, map_ssr_div β σ hX hσ] at hjoint
  have hfun : (fun ω => fStatNL X R c (yObs X β σ ω))
      = (fun p : ℝ × ℝ => (p.1 / q) / (p.2 / ((n - k : ℕ) : ℝ))) ∘ (fun ω => (N ω, C ω)) := by
    funext ω; exact hpt ω
  rw [hfun, ← Measure.map_map (by fun_prop) (hNm.prodMk hCm), hjoint, fisherF]

/-- **Non-vacuity: the one-sample t- and F-tests.** With `n = 3` observations, the intercept-only
design `X = (1, 1, 1)ᵀ`, `β = 0` and `σ = 1`: `XᵀX = 3` is invertible, `SSR ∼ χ²(2)` independently
of `β̂ = ȳ`, the t statistic for `H₀ : β = 0` (`rᵀ(XᵀX)⁻¹r = 1/3 > 0`) is `t(2)` and the F statistic
is `F(1, 2)`. -/
theorem one_sample_witness :
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let r : Fin 1 → ℝ := ![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit (Xᵀ * X).det ∧ 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) ∧ r ⬝ᵥ (0 : Fin 1 → ℝ) = 0 ∧
      IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det ∧ R *ᵥ (0 : Fin 1 → ℝ) = 0 ∧
      (stdG 3).map (fun ω => ssr X (yObs X 0 1 ω) / 1 ^ 2) = chiSq 2 ∧
      IndepFun (fun ω => olsCoef X (yObs X 0 1 ω)) (fun ω => ssr X (yObs X 0 1 ω)) (stdG 3) ∧
      (stdG 3).map (fun ω => tStatNL X r 0 (yObs X 0 1 ω)) = studentT 2 ∧
      (stdG 3).map (fun ω => fStatNL X R 0 (yObs X 0 1 ω)) = fisherF 1 2 := by
  intro X r R
  have hG : Xᵀ * X = Matrix.of fun _ _ => 3 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply]
  have hGinv : (Xᵀ * X)⁻¹ = Matrix.of fun _ _ => (3 : ℝ)⁻¹ := by
    rw [hG, Matrix.inv_def, adjugate_fin_one, det_fin_one, Ring.inverse_eq_inv]
    ext i j
    fin_cases i; fin_cases j
    simp
  have hX : IsUnit (Xᵀ * X).det := by
    rw [hG, det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hv : 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r) := by
    rw [hGinv]; simp [r, dotProduct, mulVec]
  have hR : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det := by
    rw [hGinv, det_fin_one]
    exact isUnit_iff_ne_zero.mpr (by simp [R])
  refine ⟨hX, hv, dotProduct_zero r, hR, mulVec_zero R, ?_, indepFun_ols_ssr 0 1 hX, ?_, ?_⟩
  · simpa using map_ssr_div (X := X) 0 1 hX one_ne_zero
  · simpa using map_tStatNL (X := X) 0 1 hX one_pos r 0 hv (dotProduct_zero r)
  · simpa using map_fStatNL (X := X) 0 1 hX one_ne_zero R 0 hR (mulVec_zero R)

end Model

end Econ.NormalLinear
