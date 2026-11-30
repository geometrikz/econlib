/-
# The variance of χ² and of `s²`, the χ² interval for `σ²`, and symmetry of Student's t

Hayashi, *Econometrics* (2000), §1.3–1.4; Greene, *Econometric Analysis*, §4.3 and §5.2;
Johnson, Kotz and Balakrishnan, *Continuous Univariate Distributions* vol. 1, ch. 18 and
vol. 2, ch. 28.

* `integral_pow_four_gaussianReal` : `E[Z⁴] = 3` for `Z ∼ N(0, 1)` (fourth derivative of the
  moment generating function `exp(t²/2)` at `0`).
* `variance_chiSq` : `Var(χ²(r)) = 2r`.
* `variance_ssr_div` : in the normal linear model with `n > k`,
  `Var(s²) = 2σ⁴/(n − k)`, `s² = SSR/(n − k)`.
* `sigma_sq_interval_coverage` : **exact coverage of the χ² interval for `σ²`**: for
  `0 < a`, `0 < b`, `P(SSR/b ≤ σ² ≤ SSR/a) = P(a ≤ χ²(n − k) ≤ b)`.
* `studentT_map_neg` : `t(m)` is symmetric about `0`; `studentT_Iio_neg` : the two tails agree,
  `P(T < −a) = P(T > a)`.
* `variance_witness` : the one-sample model with `n = 3` and a numerical case.
-/
module

public import EconLean.Econometrics.NormalLinearMoments
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

namespace Econ.NormalLinear

open MeasureTheory ProbabilityTheory Matrix WithLp Econ.Asymptotics

section Moments

private lemma deriv_cubic_mul_exp (a b c d : ℝ) :
    deriv (fun t : ℝ => (a + b * t + c * t ^ 2 + d * t ^ 3) * Real.exp (1 * t ^ 2 / 2))
      = fun t => ((b + 2 * c * t + 3 * d * t ^ 2) + (a + b * t + c * t ^ 2 + d * t ^ 3) * t)
          * Real.exp (1 * t ^ 2 / 2) := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3)
      (b + 2 * c * t + 3 * d * t ^ 2) t :=
    ((((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).add
      ((hasDerivAt_pow 2 t).const_mul c)).add ((hasDerivAt_pow 3 t).const_mul d)).congr_deriv
      (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (1 * t ^ 2 / 2)) (Real.exp (1 * t ^ 2 / 2) * t) t :=
    ((((hasDerivAt_pow 2 t).const_mul 1).div_const 2).exp).congr_deriv (by norm_num)
  refine (h1.mul h2).deriv.trans ?_
  ring

/-- `E[Z⁴] = 3` for `Z ∼ N(0, 1)`. -/
theorem integral_pow_four_gaussianReal : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  simp only [Pi.pow_apply] at h
  rw [← h]
  simp only [zero_mul, zero_add, NNReal.coe_one]
  have e0 : (fun t : ℝ => Real.exp (1 * t ^ 2 / 2))
      = fun t => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (1 * t ^ 2 / 2) := by
    funext t; ring
  rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, e0, deriv_cubic_mul_exp]
  -- first derivative: `t e^{t²/2}`
  have e1 : (fun t : ℝ => ((0 + 2 * 0 * t + 3 * 0 * t ^ 2) + (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * t)
      * Real.exp (1 * t ^ 2 / 2))
      = fun t => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (1 * t ^ 2 / 2) := by
    funext t; ring
  rw [e1, deriv_cubic_mul_exp]
  -- second derivative: `(1 + t²) e^{t²/2}`
  have e2 : (fun t : ℝ => ((1 + 2 * 0 * t + 3 * 0 * t ^ 2) + (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * t)
      * Real.exp (1 * t ^ 2 / 2))
      = fun t => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * Real.exp (1 * t ^ 2 / 2) := by
    funext t; ring
  rw [e2, deriv_cubic_mul_exp]
  -- third derivative: `(3t + t³) e^{t²/2}`
  have e3 : (fun t : ℝ => ((0 + 2 * 1 * t + 3 * 0 * t ^ 2) + (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * t)
      * Real.exp (1 * t ^ 2 / 2))
      = fun t => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3) * Real.exp (1 * t ^ 2 / 2) := by
    funext t; ring
  rw [e3, deriv_cubic_mul_exp]
  norm_num

/-- `E[Z²] = 1` for `Z ∼ N(0, 1)`. -/
lemma integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
  simp only [variance_id_gaussianReal, id, integral_id_gaussianReal, sub_zero,
    NNReal.coe_one] at this
  exact this.symm

lemma memLp_sq_gaussianReal : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have := integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
    (μ := gaussianReal 0 1) (by simp) 4
  convert this using 2 with x
  ring

/-- `Var(Z²) = 2` for `Z ∼ N(0, 1)`. -/
lemma variance_sq_gaussianReal : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub memLp_sq_gaussianReal]
  have h4 : ∫ x, ((fun x : ℝ => x ^ 2) ^ 2) x ∂gaussianReal 0 1 = 3 := by
    simp only [Pi.pow_apply]
    rw [← integral_pow_four_gaussianReal]
    congr 1; funext x; ring
  rw [h4, integral_sq_gaussianReal]
  norm_num

/-- **Variance of χ²**: `Var(χ²(r)) = 2r`. -/
theorem variance_chiSq (r : ℕ) : Var[id; chiSq r] = 2 * r := by
  rw [chiSq, variance_map aemeasurable_id
    (by fun_prop : Measurable (fun z : Fin r → ℝ => ∑ i, z i ^ 2)).aemeasurable]
  have hsum : (id ∘ fun z : Fin r → ℝ => ∑ i, z i ^ 2)
      = ∑ i : Fin r, fun z : Fin r → ℝ => (fun x : ℝ => x ^ 2) (z i) := by
    funext z; simp
  rw [hsum, variance_sum_pi (X := fun _ : Fin r => fun x : ℝ => x ^ 2)
    (fun _ => memLp_sq_gaussianReal)]
  simp [variance_sq_gaussianReal, mul_comm]

end Moments

variable {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (β : Fin k → ℝ) (σ : ℝ)

/-- **Variance of `s²`** in the normal linear model: `Var(SSR/(n − k)) = 2σ⁴/(n − k)` for
`n > k`, `σ ≠ 0`. -/
theorem variance_ssr_div (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) (hnk : k < n) :
    Var[fun ω => ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ); stdG n]
      = 2 * σ ^ 4 / ((n - k : ℕ) : ℝ) := by
  have hm : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hnk).ne'
  have hC : Var[fun ω => ssr X (yObs X β σ ω) / σ ^ 2; stdG n] = 2 * ((n - k : ℕ) : ℝ) := by
    rw [← variance_chiSq, ← map_ssr_div β σ hX hσ,
      variance_map aemeasurable_id ((measurable_ssr_yObs (X := X) β σ).div_const _).aemeasurable]
    rfl
  have heq : (fun ω => ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ))
      = fun ω => (σ ^ 2 / ((n - k : ℕ) : ℝ)) * (ssr X (yObs X β σ ω) / σ ^ 2) := by
    funext ω
    field_simp
  rw [heq, variance_const_mul, hC]
  field_simp

/-- **Exact coverage of the χ² confidence interval for `σ²`**: for `0 < a` and `0 < b`,
`P(SSR/b ≤ σ² ≤ SSR/a) = P(a ≤ χ²(n − k) ≤ b)`. (With `a`, `b` the `α/2` and `1 − α/2`
quantiles of `χ²(n − k)` this is the textbook `1 − α` interval; quantiles are not constructed
here.) -/
theorem sigma_sq_interval_coverage (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (stdG n) {ω | σ ^ 2 ∈ Set.Icc (ssr X (yObs X β σ ω) / b) (ssr X (yObs X β σ ω) / a)}
      = chiSq (n - k) (Set.Icc a b) := by
  have hs : 0 < σ ^ 2 := by positivity
  rw [← map_ssr_div β σ hX hσ, Measure.map_apply
    ((measurable_ssr_yObs (X := X) β σ).div_const _) measurableSet_Icc]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage]
  rw [div_le_iff₀ hb, le_div_iff₀ ha, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Symmetry of Student's t**: `−T ∼ T` for `T ∼ t(m)`. -/
theorem studentT_map_neg (m : ℕ) : (studentT m).map (fun x => -x) = studentT m := by
  have hf : Measurable (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / m)) := by fun_prop
  rw [studentT, Measure.map_map (by fun_prop) hf]
  have hcomp : (fun x : ℝ => -x) ∘ (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / m))
      = (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / m)) ∘ Prod.map (fun x : ℝ => -x) id := by
    funext p; simp [neg_div]
  rw [hcomp, ← Measure.map_map hf (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, gaussianReal_map_neg, neg_zero,
    Measure.map_id]

/-- The two tails of `t(m)` agree: `P(T < −a) = P(T > a)`. -/
theorem studentT_Iio_neg (m : ℕ) (a : ℝ) : studentT m (Set.Iio (-a)) = studentT m (Set.Ioi a) := by
  conv_lhs => rw [← studentT_map_neg m]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext x
  simp

/-- **Non-vacuity.** `Var(χ²(3)) = 6`; in the one-sample model with three observations
(`β = 0`, `σ = 1`), `Var(s²) = 1` and `P(SSR/6 ≤ 1 ≤ SSR) = P(1 ≤ χ²(2) ≤ 6)`; and
`P(t(2) < −1) = P(t(2) > 1)`. -/
theorem variance_witness :
    Var[id; chiSq 3] = 6 ∧
    Var[fun ω => ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / ((3 - 1 : ℕ) : ℝ); stdG 3] = 1 ∧
    (stdG 3) {ω | (1 : ℝ) ^ 2 ∈ Set.Icc (ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / 6)
        (ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / 1)} = chiSq 2 (Set.Icc 1 6) ∧
    studentT 2 (Set.Iio (-1)) = studentT 2 (Set.Ioi 1) := by
  refine ⟨?_, ?_, ?_, studentT_Iio_neg 2 1⟩
  · rw [variance_chiSq]; norm_num
  · rw [variance_ssr_div (X := onesDesign 2) 0 1 (onesDesign_isUnit 2) one_ne_zero (by norm_num)]
    norm_num
  · exact sigma_sq_interval_coverage (X := onesDesign 2) 0 1 (onesDesign_isUnit 2) one_ne_zero
      one_pos (by norm_num)

end Econ.NormalLinear
