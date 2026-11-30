/-
# Exact t confidence intervals, and the mean of the noncentral χ²

Hayashi, *Econometrics* (2000), §1.4 ("confidence interval"); Greene, *Econometric Analysis*,
§5.2; Johnson, Kotz and Balakrishnan, *Continuous Univariate Distributions* vol. 2, ch. 29.

* `ssr_ne_zero_ae` : in the normal linear model with `n > k`, `SSR ≠ 0` almost surely.
* `t_interval_coverage` : **exact coverage of the t interval**: with
  `se = √(s² rᵀ(XᵀX)⁻¹r)`, `P(rᵀβ ∈ [rᵀβ̂ − a·se, rᵀβ̂ + a·se]) = P(|t(n − k)| ≤ a)` for every
  `a` (so a critical value `a` with `P(|t(n − k)| ≤ a) = 1 − α` gives coverage exactly `1 − α`;
  quantiles of `t(n − k)` are not constructed here).
* `integral_ncChiSq` : the mean of the noncentral χ² with mean vector `μ` is `|ι| + ‖μ‖²`
  (noncentrality convention `λ = ‖μ‖²`, not `λ/2`)
  (degrees of freedom plus noncentrality); `integral_ncChiSq_whitened` : for the local Wald limit
  `ncChiSq(M^{-1/2}h)` this is `q + hᵀM⁻¹h`.
* `ci_witness` : the one-sample interval (`n = 3`) and a noncentral χ² mean.
-/
module

public import EconLean.Econometrics.NormalLinearMoments
public import EconLean.Econometrics.Asymptotics.LocalPower

@[expose] public section

namespace Econ.NormalLinear

open MeasureTheory ProbabilityTheory Matrix WithLp Econ.Asymptotics
open scoped MatrixOrder

variable {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (β : Fin k → ℝ) (σ : ℝ)

/-- With `n > k` and `σ ≠ 0`, the SSR is almost surely nonzero (`χ²(n − k)` has no atom at `0`). -/
theorem ssr_ne_zero_ae (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0) (hnk : k < n) :
    ∀ᵐ ω ∂(stdG n), ssr X (yObs X β σ ω) ≠ 0 := by
  have hC := map_ssr_div β σ hX hσ
  have h0 : (stdG n).map (fun ω => ssr X (yObs X β σ ω) / σ ^ 2) {0} = 0 := by
    rw [hC]; exact chiSq_singleton (Nat.sub_pos_of_lt hnk) 0
  rw [Measure.map_apply ((measurable_ssr_yObs (X := X) β σ).div_const _)
    (measurableSet_singleton 0)] at h0
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hω
  simp [hω]

/-- **Exact coverage of the t confidence interval** in the normal linear model: for `n > k`,
`σ > 0` and `rᵀ(XᵀX)⁻¹r > 0`, with `se = √(SSR/(n − k) · rᵀ(XᵀX)⁻¹r)`, the interval
`[rᵀβ̂ − a·se, rᵀβ̂ + a·se]` contains `rᵀβ` with probability `P(|T| ≤ a)`, `T ∼ t(n − k)`. -/
theorem t_interval_coverage (hX : IsUnit (Xᵀ * X).det) (hσ : 0 < σ) (hnk : k < n)
    (r : Fin k → ℝ) (hv : 0 < r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r)) (a : ℝ) :
    (stdG n) {ω | r ⬝ᵥ β ∈ Set.Icc
        (r ⬝ᵥ olsCoef X (yObs X β σ ω) - a * Real.sqrt (ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ)
          * (r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r))))
        (r ⬝ᵥ olsCoef X (yObs X β σ ω) + a * Real.sqrt (ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ)
          * (r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r))))}
      = studentT (n - k) {x | |x| ≤ a} := by
  have hm : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hnk
  have htm : Measurable (fun ω => tStatNL X r (r ⬝ᵥ β) (yObs X β σ ω)) := by
    unfold tStatNL ssr resid olsCoef yObs; fun_prop
  rw [← map_tStatNL β σ hX hσ r (r ⬝ᵥ β) hv rfl,
    Measure.map_apply htm (measurableSet_le continuous_abs.measurable measurable_const)]
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ssr_ne_zero_ae β σ hX hσ.ne' hnk] with ω hω
  have hssr : 0 < ssr X (yObs X β σ ω) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hω)
    unfold ssr dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hse : 0 < Real.sqrt (ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ)
      * (r ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ r))) :=
    Real.sqrt_pos.mpr (mul_pos (div_pos hssr hm) hv)
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, tStatNL, abs_div]
  rw [abs_of_pos hse, div_le_iff₀ hse, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- `E[(Z + a)²] = 1 + a²` for `Z ∼ N(0, 1)`. -/
lemma integral_add_sq_gaussian (a : ℝ) : ∫ x, (x + a) ^ 2 ∂gaussianReal 0 1 = 1 + a ^ 2 := by
  have h1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    simp only [variance_id_gaussianReal, id, integral_id_gaussianReal, sub_zero,
      NNReal.coe_one] at this
    exact this.symm
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hexp : (fun x : ℝ => (x + a) ^ 2) = fun x => x ^ 2 + (2 * a * x + a ^ 2) := by
    funext x; ring
  have h3 : Integrable (fun x : ℝ => 2 * a * x) (gaussianReal 0 1) := hid.const_mul (2 * a)
  have h2 : Integrable (fun x : ℝ => 2 * a * x + a ^ 2) (gaussianReal 0 1) :=
    h3.add (integrable_const _)
  rw [hexp, integral_add hsq h2, integral_add h3 (integrable_const _), integral_const_mul, h1,
    integral_id_gaussianReal, integral_const]
  simp

/-- **Mean of the noncentral χ²**: `E[χ²(μ)] = |ι| + ‖μ‖²`. -/
theorem integral_ncChiSq {ι : Type*} [Fintype ι] (μ : ι → ℝ) :
    ∫ x, x ∂ncChiSq μ = Fintype.card ι + μ ⬝ᵥ μ := by
  have hsq : ∀ a : ℝ, Integrable (fun x : ℝ => (x + a) ^ 2) (gaussianReal 0 1) := fun a => by
    have h2 : MemLp (fun x : ℝ => x + a) 2 (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).add (memLp_const a)
    exact h2.integrable_sq
  have hint : ∀ i : ι, Integrable (fun z : ι → ℝ => (z i + μ i) ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) := fun i =>
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => (x + μ i) ^ 2) (hsq (μ i))
  rw [ncChiSq, integral_map (f := fun x : ℝ => x)
    (by fun_prop : Measurable (fun z : ι → ℝ => ∑ i, (z i + μ i) ^ 2)).aemeasurable
    aestronglyMeasurable_id, integral_finsetSum _ (fun i _ => hint i)]
  have he : ∀ i : ι, ∫ z : ι → ℝ, (z i + μ i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1)
      = 1 + μ i ^ 2 := fun i =>
    (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => (x + μ i) ^ 2) (hsq (μ i)).aestronglyMeasurable).trans
      (integral_add_sq_gaussian (μ i))
  rw [Finset.sum_congr rfl fun i _ => he i]
  simp [Finset.sum_add_distrib, dotProduct, sq]

/-- The mean of the local Wald limit `ncChiSq(M^{-1/2} h)` is `q + hᵀM⁻¹h` for positive definite
`M`. -/
theorem integral_ncChiSq_whitened {q : Type*} [Fintype q] [DecidableEq q] {M : Matrix q q ℝ}
    (hM : M.PosDef) (h : q → ℝ) :
    ∫ x, x ∂ncChiSq ((CFC.sqrt M)⁻¹ *ᵥ h) = Fintype.card q + h ⬝ᵥ (M⁻¹ *ᵥ h) := by
  rw [integral_ncChiSq, noncentrality_eq hM]

/-- **Non-vacuity.** In the one-sample model (`n = 3`, intercept only, `β = 0`, `σ = 1`,
`r = 1`, `rᵀ(XᵀX)⁻¹r = 1/3`) the t interval with half-width `a·se` covers `β` with probability
`P(|t(2)| ≤ a)`; and `E[χ²(μ)] = 3` for `μ = (1, 0)`. -/
theorem ci_witness (a : ℝ) :
    (stdG 3) {ω | ![(1 : ℝ)] ⬝ᵥ 0 ∈ Set.Icc
        (![1] ⬝ᵥ olsCoef (onesDesign 2) (yObs (onesDesign 2) 0 1 ω)
          - a * Real.sqrt (ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / ((3 - 1 : ℕ) : ℝ)
            * (![1] ⬝ᵥ (((onesDesign 2)ᵀ * onesDesign 2)⁻¹ *ᵥ ![1]))))
        (![1] ⬝ᵥ olsCoef (onesDesign 2) (yObs (onesDesign 2) 0 1 ω)
          + a * Real.sqrt (ssr (onesDesign 2) (yObs (onesDesign 2) 0 1 ω) / ((3 - 1 : ℕ) : ℝ)
            * (![1] ⬝ᵥ (((onesDesign 2)ᵀ * onesDesign 2)⁻¹ *ᵥ ![1]))))}
      = studentT 2 {x | |x| ≤ a} ∧
    ∫ x, x ∂ncChiSq ![(1 : ℝ), 0] = 3 := by
  refine ⟨?_, ?_⟩
  · have hv : 0 < ![(1 : ℝ)] ⬝ᵥ (((onesDesign 2)ᵀ * onesDesign 2)⁻¹ *ᵥ ![1]) := by
      rw [onesDesign_v]; positivity
    exact t_interval_coverage (X := onesDesign 2) 0 1 (onesDesign_isUnit 2) one_pos
      (by norm_num) ![1] hv a
  · rw [integral_ncChiSq]; simp [dotProduct, Fin.sum_univ_two]; norm_num

end Econ.NormalLinear
