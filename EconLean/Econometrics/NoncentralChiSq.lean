/-
# The noncentral χ²: dependence only on (degrees of freedom, noncentrality), and its variance

Johnson, Kotz and Balakrishnan, *Continuous Univariate Distributions* vol. 2 (1995), ch. 29;
Rao, *Linear Statistical Inference* (1973) §3b.2.

For `μ : ι → ℝ`, `ncChiSq μ` (from `Asymptotics.LocalPower`) is the law of `∑ᵢ (Zᵢ + μᵢ)²`
with independent standard normals `Zᵢ`. The noncentrality convention is `λ = ‖μ‖² = μ ⬝ μ`.

* `ncChiSq_eq_of_dotProduct_eq` : **the law depends on `μ` only through `‖μ‖²`**: if
  `μ ⬝ μ = ν ⬝ ν` then `ncChiSq μ = ncChiSq ν` (reflect `μ` onto `ν` and use rotation
  invariance of the standard Gaussian).
* `integral_pow_three_gaussianReal` : `E[Z³] = 0`.
* `variance_add_sq_gaussianReal` : `Var((Z + a)²) = 2 + 4a²`.
* `variance_ncChiSq` : **`Var(χ²(μ)) = 2|ι| + 4‖μ‖²`**, i.e. `2(q + 2λ)`.
* `ncChiSq_witness` : `ncChiSq (3, 4) = ncChiSq (5, 0)` and its variance is `104`.
-/
module

public import EconLean.Econometrics.NormalLinearVariance
public import EconLean.Econometrics.NormalLinearCI
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Matrix WithLp Econ.NormalLinear

section Invariance

variable {ι : Type*} [Fintype ι]

/-- The noncentral χ² as a pushforward of the standard Gaussian on `EuclideanSpace ℝ ι`:
`χ²(μ)` is the law of `‖W + μ‖²`. -/
lemma ncChiSq_eq_map_stdGaussian (μ : ι → ℝ) :
    ncChiSq μ = (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun w => ‖w + toLp 2 μ‖ ^ 2) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), ncChiSq]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **The noncentral χ² depends on its mean vector only through `‖μ‖²`.** -/
theorem ncChiSq_eq_of_dotProduct_eq {μ ν : ι → ℝ} (h : μ ⬝ᵥ μ = ν ⬝ᵥ ν) :
    ncChiSq μ = ncChiSq ν := by
  set m : EuclideanSpace ℝ ι := toLp 2 μ
  set v : EuclideanSpace ℝ ι := toLp 2 ν
  have hnorm : ‖m‖ = ‖v‖ := by
    have hsq : ‖m‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simpa [m, v, dotProduct, sq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  set R := (ℝ ∙ (m - v))ᗮ.reflection
  have hR : R m = v := Submodule.reflection_sub hnorm
  have hG : (stdGaussian (EuclideanSpace ℝ ι)).map R = stdGaussian (EuclideanSpace ℝ ι) :=
    stdGaussian_map R
  rw [ncChiSq_eq_map_stdGaussian, ncChiSq_eq_map_stdGaussian]
  conv_rhs => rw [← hG, Measure.map_map (by fun_prop) R.continuous.measurable]
  congr 1
  funext w
  simp only [Function.comp_apply]
  change ‖w + m‖ ^ 2 = ‖R w + v‖ ^ 2
  rw [← hR, ← map_add, LinearIsometryEquiv.norm_map]

end Invariance

section Variance

lemma integrable_pow_gaussianReal (a : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p) (gaussianReal a 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) p

/-- `E[Z³] = 0` for `Z ∼ N(0, 1)` (symmetry). -/
theorem integral_pow_three_gaussianReal : ∫ x, x ^ 3 ∂gaussianReal 0 1 = 0 := by
  have h : ∫ x, x ^ 3 ∂gaussianReal 0 1 = ∫ x, (-x) ^ 3 ∂gaussianReal 0 1 := by
    have hn := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [neg_zero] at hn
    conv_lhs => rw [← hn]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h' : ∫ x, (-x) ^ 3 ∂gaussianReal 0 1 = -∫ x, x ^ 3 ∂gaussianReal 0 1 := by
    rw [← integral_neg]; congr 1; funext x; ring
  linarith

/-- `E[(Z + a)⁴] = 3 + 6a² + a⁴` for `Z ∼ N(0, 1)`. -/
lemma integral_add_pow_four_gaussianReal (a : ℝ) :
    ∫ x, (x + a) ^ 4 ∂gaussianReal 0 1 = 3 + 6 * a ^ 2 + a ^ 4 := by
  have hp := integrable_pow_gaussianReal 0
  have hexp : (fun x : ℝ => (x + a) ^ 4)
      = fun x => x ^ 4 + (4 * a * x ^ 3 + (6 * a ^ 2 * x ^ 2 + (4 * a ^ 3 * x ^ 1 + a ^ 4))) := by
    funext x; ring
  have i1 : Integrable (fun x : ℝ => 4 * a ^ 3 * x ^ 1) (gaussianReal 0 1) := (hp 1).const_mul _
  have i2 : Integrable (fun x : ℝ => 6 * a ^ 2 * x ^ 2) (gaussianReal 0 1) := (hp 2).const_mul _
  have i3 : Integrable (fun x : ℝ => 4 * a * x ^ 3) (gaussianReal 0 1) := (hp 3).const_mul _
  have j1 : Integrable (fun x : ℝ => 4 * a ^ 3 * x ^ 1 + a ^ 4) (gaussianReal 0 1) :=
    i1.add (integrable_const _)
  have j2 : Integrable (fun x : ℝ => 6 * a ^ 2 * x ^ 2 + (4 * a ^ 3 * x ^ 1 + a ^ 4))
      (gaussianReal 0 1) := i2.add j1
  have j3 : Integrable (fun x : ℝ => 4 * a * x ^ 3 + (6 * a ^ 2 * x ^ 2 + (4 * a ^ 3 * x ^ 1 + a ^ 4)))
      (gaussianReal 0 1) := i3.add j2
  rw [hexp, integral_add (hp 4) j3, integral_add i3 j2, integral_add i2 j1,
    integral_add i1 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_pow_four_gaussianReal,
    integral_pow_three_gaussianReal, integral_sq_gaussianReal, integral_const]
  simp only [pow_one, integral_id_gaussianReal, probReal_univ, one_smul]
  ring

lemma memLp_add_sq_gaussianReal (a : ℝ) :
    MemLp (fun x : ℝ => (x + a) ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h4 : Integrable (fun x : ℝ => x ^ 4) ((gaussianReal 0 1).map (· + a)) := by
    rw [gaussianReal_map_add_const, zero_add]
    exact integrable_pow_gaussianReal a 4
  have := (integrable_map_measure (by fun_prop) (by fun_prop)).mp h4
  convert this using 2 with x
  simp only [Function.comp_apply]
  ring

/-- `Var((Z + a)²) = 2 + 4a²` for `Z ∼ N(0, 1)`. -/
lemma variance_add_sq_gaussianReal (a : ℝ) :
    Var[fun x : ℝ => (x + a) ^ 2; gaussianReal 0 1] = 2 + 4 * a ^ 2 := by
  rw [variance_eq_sub (memLp_add_sq_gaussianReal a)]
  have h4 : ∫ x, ((fun x : ℝ => (x + a) ^ 2) ^ 2) x ∂gaussianReal 0 1 = 3 + 6 * a ^ 2 + a ^ 4 := by
    simp only [Pi.pow_apply]
    rw [← integral_add_pow_four_gaussianReal]
    congr 1; funext x; ring
  rw [h4, integral_add_sq_gaussian]
  ring

/-- **Variance of the noncentral χ²**: `Var(χ²(μ)) = 2|ι| + 4‖μ‖²`. -/
theorem variance_ncChiSq {ι : Type*} [Fintype ι] (μ : ι → ℝ) :
    Var[id; ncChiSq μ] = 2 * Fintype.card ι + 4 * (μ ⬝ᵥ μ) := by
  rw [ncChiSq, variance_map aemeasurable_id
    (by fun_prop : Measurable (fun z : ι → ℝ => ∑ i, (z i + μ i) ^ 2)).aemeasurable]
  have hsum : (id ∘ fun z : ι → ℝ => ∑ i, (z i + μ i) ^ 2)
      = ∑ i : ι, fun z : ι → ℝ => (fun x : ℝ => (x + μ i) ^ 2) (z i) := by
    funext z; simp
  rw [hsum, variance_sum_pi (X := fun i : ι => fun x : ℝ => (x + μ i) ^ 2)
    (fun i => memLp_add_sq_gaussianReal (μ i))]
  rw [Finset.sum_congr rfl (fun i _ => variance_add_sq_gaussianReal (μ i)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [dotProduct, sq]
  ring

end Variance

/-- **Non-vacuity.** `χ²((3, 4)) = χ²((5, 0))` (both have `λ = 25`), and the variance is
`2·2 + 4·25 = 104`. -/
theorem ncChiSq_witness :
    ncChiSq ![(3 : ℝ), 4] = ncChiSq ![(5 : ℝ), 0] ∧ Var[id; ncChiSq ![(3 : ℝ), 4]] = 104 := by
  refine ⟨ncChiSq_eq_of_dotProduct_eq ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]; norm_num
  · rw [variance_ncChiSq]; simp [dotProduct, Fin.sum_univ_two]; norm_num

end Econ.Asymptotics
