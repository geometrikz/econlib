/-
# Strong consistency of White's heteroskedasticity-robust (HC0) covariance estimator

White (1980), Thm 1; Hayashi, *Econometrics* (2000), Prop. 2.4 and §2.5;
Wooldridge (2010), §4.2.3.

**The model.** `yᵢ = xᵢᵀβ + εᵢ` with `(xᵢ, εᵢ)` i.i.d. (pairwise independence suffices),
`E[x xᵀ]` nonsingular, `E[x ε] = 0`; errors may be conditionally heteroskedastic. With the OLS
estimator `β̂ₙ` from the first `n` observations and residuals `eᵢ = yᵢ − xᵢᵀβ̂ₙ`:

* `hc0Meat` : `Ŝₙ = n⁻¹ Σᵢ eᵢ² xᵢxᵢᵀ` (White's "meat");
* `sampleGram` : `Sₙ = n⁻¹ Σᵢ xᵢxᵢᵀ`;
* `hc0Var` : the sandwich `Sₙ⁻¹ Ŝₙ Sₙ⁻¹`, the HC0 estimator of the asymptotic variance of
  `√n(β̂ₙ − β)`.

**The results.**

* `hc0Meat_eq` : the exact algebraic decomposition
  `Ŝₙ = n⁻¹Σε²xxᵀ − 2 Σ_c d_c n⁻¹Σ ε x xᵀ x_c + Σ_{c,c'} d_c d_{c'} n⁻¹Σ x xᵀ x_c x_{c'}` with
  `d = β̂ₙ − β`.
* `hc0Meat_consistent` : under the hypotheses of `ols_consistent` plus finite moments
  `E[ε² x_a x_b]`, `E[ε x_a x_b x_c]`, `E[x_a x_b x_c x_d]`, `Ŝₙ → E[ε² x xᵀ]` almost surely.
* `hc0Var_consistent` : `Sₙ⁻¹ Ŝₙ Sₙ⁻¹ → Q⁻¹ Ω Q⁻¹` almost surely, `Q = E[x xᵀ]`,
  `Ω = E[ε² x xᵀ]`.
* `hc0_witness` : a genuine i.i.d. sample (`εᵢ` i.i.d. `N(0, 1)` on the infinite product space,
  `xᵢ = 1`) satisfies every hypothesis, with `Ω = Q = 1`. This witness is homoskedastic with
  `k = 1`, so it shows joint satisfiability but not a case where `Ω ≠ σ²Q`; see
  `hc0_hetero_witness` (`HC0Heteroskedastic`) for a heteroskedastic example.

**Scope and encoding.** White's Thm 1 allows independent, non-identically distributed data; here
only the i.i.d. (pairwise independent, identically distributed) case is treated. As in
`OLSConsistency`, the i.i.d. case replaces Hayashi's ergodic-stationary
assumption; Etemadi's strong law (`strong_law_ae`) supplies every sample-moment limit.
-/
module

public import EconLean.Econometrics.Asymptotics.OLSConsistency
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {k : Type*} [Fintype k]

/-- OLS from the first `n` observations. -/
noncomputable def olsN [DecidableEq k] (x : ℕ → Ω → k → ℝ) (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    k → ℝ :=
  OLS.ols (designMatrix x n ω) (fun i : Fin n => y i ω)

/-- White's HC0 "meat" `Ŝₙ = n⁻¹ Σᵢ eᵢ² xᵢxᵢᵀ`, `eᵢ = yᵢ − xᵢᵀβ̂ₙ`. -/
noncomputable def hc0Meat [DecidableEq k] (x : ℕ → Ω → k → ℝ) (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ *
    ∑ i ∈ range n, (y i ω - x i ω ⬝ᵥ olsN x y n ω) ^ 2 * x i ω a * x i ω b

/-- The sample second-moment matrix `Sₙ = n⁻¹ Σᵢ xᵢxᵢᵀ`. -/
noncomputable def sampleGram (x : ℕ → Ω → k → ℝ) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω a * x i ω b

/-- The HC0 sandwich estimator `Sₙ⁻¹ Ŝₙ Sₙ⁻¹`. -/
noncomputable def hc0Var [DecidableEq k] (x : ℕ → Ω → k → ℝ) (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  (sampleGram x n ω)⁻¹ * hc0Meat x y n ω * (sampleGram x n ω)⁻¹

/-- The population "meat" `Ω = E[ε² x xᵀ]`. -/
noncomputable def robustMeat (μ : Measure Ω) (x : Ω → k → ℝ) (ε : Ω → ℝ) : Matrix k k ℝ :=
  Matrix.of fun a b => ∫ ω, ε ω ^ 2 * x ω a * x ω b ∂μ

omit [Fintype k] in
/-- Etemadi's strong law for a scalar function of an i.i.d. pair sequence. -/
lemma slln_pair (x : ℕ → Ω → k → ℝ) (ε : ℕ → Ω → ℝ)
    (hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[μ] (fun ω => (x j ω, ε j ω)))
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) μ μ)
    {f : (k → ℝ) × ℝ → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (x 0 ω, ε 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (x i ω, ε i ω)) atTop
      (𝓝 (∫ ω, f (x 0 ω, ε 0 ω) ∂μ)) := by
  have := strong_law_ae (μ := μ) (fun i ω => f (x i ω, ε i ω)) hint
    (fun i j hij => (hindep hij).comp hf hf) (fun i => (hident i).comp hf)
  simpa only [smul_eq_mul] using this

/-- Pointwise expansion of a squared residual times `x_a x_b`. -/
lemma resid_sq_expand (e xa xb : ℝ) (xv d : k → ℝ) :
    (e - xv ⬝ᵥ d) ^ 2 * xa * xb = e ^ 2 * xa * xb - 2 * ∑ c, d c * (e * xa * xb * xv c)
      + ∑ c, ∑ c', d c * d c' * (xa * xb * xv c * xv c') := by
  have h1 : ∑ c, d c * (e * xa * xb * xv c) = e * xa * xb * (xv ⬝ᵥ d) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ c, ∑ c', d c * d c' * (xa * xb * xv c * xv c') = xa * xb * (xv ⬝ᵥ d) ^ 2 := by
    rw [sq, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c' _ => by ring
  rw [h1, h2]; ring

private lemma sum_mul_avg {ι : Type*} (s : Finset ι) (t : Finset ℕ) (w : ι → ℝ) (g : ℕ → ι → ℝ)
    (r : ℝ) : ∑ c ∈ s, w c * (r * ∑ i ∈ t, g i c) = r * ∑ i ∈ t, ∑ c ∈ s, w c * g i c := by
  calc ∑ c ∈ s, w c * (r * ∑ i ∈ t, g i c) = ∑ c ∈ s, ∑ i ∈ t, r * (w c * g i c) :=
        Finset.sum_congr rfl fun c _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ t, ∑ c ∈ s, r * (w c * g i c) := Finset.sum_comm
    _ = r * ∑ i ∈ t, ∑ c ∈ s, w c * g i c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

private lemma sum_avg {ι : Type*} (s : Finset ι) (t : Finset ℕ) (g : ℕ → ι → ℝ) (r : ℝ) :
    ∑ c ∈ s, r * ∑ i ∈ t, g i c = r * ∑ i ∈ t, ∑ c ∈ s, g i c := by
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- **Decomposition of the HC0 meat** in terms of `d = β̂ₙ − β` and sample moments. -/
lemma hc0Meat_eq [DecidableEq k] (x : ℕ → Ω → k → ℝ) (ε : ℕ → Ω → ℝ) (β : k → ℝ) (n : ℕ)
    (ω : Ω) (a b : k) :
    hc0Meat x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω a b
      = (n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω ^ 2 * x i ω a * x i ω b
        - 2 * ∑ c, (olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω c - β c) *
            ((n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω * x i ω a * x i ω b * x i ω c)
        + ∑ c, ∑ c', (olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω c - β c) *
            (olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω c' - β c') *
            ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω a * x i ω b * x i ω c * x i ω c') := by
  set d := olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω - β with hd
  have key : ∀ c, olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω c - β c = d c := fun c => rfl
  have hres : ∀ i, x i ω ⬝ᵥ β + ε i ω - x i ω ⬝ᵥ olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω
      = ε i ω - x i ω ⬝ᵥ d := by
    intro i; rw [hd, dotProduct_sub]; ring
  simp only [key]
  simp only [hc0Meat, Matrix.of_apply, hres, resid_sq_expand]
  clear_value d
  rw [sum_mul_avg, Finset.sum_congr rfl fun c _ => sum_mul_avg _ _ (fun c' => d c * d c') _ _,
    sum_avg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

variable [DecidableEq k]

/-- **Strong consistency of White's HC0 meat**: `n⁻¹ Σ eᵢ² xᵢxᵢᵀ → E[ε² x xᵀ]` a.s. -/
theorem hc0Meat_consistent [IsProbabilityMeasure μ] (x : ℕ → Ω → k → ℝ) (ε : ℕ → Ω → ℝ)
    (β : k → ℝ)
    (hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[μ] (fun ω => (x j ω, ε j ω)))
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) μ μ)
    (hxx : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) μ)
    (hxε : ∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) μ)
    (hexo : ∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂μ = 0)
    (hrank : IsUnit (secondMoment μ (x 0)).det)
    (hεxx : ∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) μ)
    (hεxxx : ∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) μ)
    (hxxxx : ∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => hc0Meat x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω) atTop
      (𝓝 (robustMeat μ (x 0) (ε 0))) := by
  have hβ := ols_consistent x ε β hindep hident hxx hxε hexo hrank
  have hA : ∀ᵐ ω ∂μ, ∀ a b, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω ^ 2 * x i ω a * x i ω b) atTop
      (𝓝 (∫ ω, ε 0 ω ^ 2 * x 0 ω a * x 0 ω b ∂μ)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      slln_pair x ε hindep hident (f := fun p => p.2 ^ 2 * p.1 a * p.1 b) (by fun_prop) (hεxx a b)
  have hB : ∀ᵐ ω ∂μ, ∀ a b c, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, ε i ω * x i ω a * x i ω b * x i ω c) atTop
      (𝓝 (∫ ω, ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c ∂μ)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun c =>
      slln_pair x ε hindep hident (f := fun p => p.2 * p.1 a * p.1 b * p.1 c) (by fun_prop)
        (hεxxx a b c)
  have hC : ∀ᵐ ω ∂μ, ∀ a b c c', Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω a * x i ω b * x i ω c * x i ω c') atTop
      (𝓝 (∫ ω, x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c' ∂μ)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun c => ae_all_iff.2 fun c' =>
      slln_pair x ε hindep hident (f := fun p => p.1 a * p.1 b * p.1 c * p.1 c') (by fun_prop)
        (hxxxx a b c c')
  filter_upwards [hβ, hA, hB, hC] with ω hβω hAω hBω hCω
  have hd : ∀ c, Tendsto (fun n => olsN x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω c - β c) atTop
      (𝓝 0) := fun c => by
    have := (((continuous_apply c).tendsto β).comp hβω).sub_const (β c)
    rw [sub_self] at this
    exact this
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp_rw [hc0Meat_eq x ε β _ ω a b]
  have hval : robustMeat μ (x 0) (ε 0) a b
      = (∫ ω, ε 0 ω ^ 2 * x 0 ω a * x 0 ω b ∂μ)
        - 2 * ∑ c, (0 : ℝ) * ∫ ω, ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c ∂μ
        + ∑ c, ∑ c', (0 : ℝ) * 0 * ∫ ω, x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c' ∂μ := by
    simp [robustMeat]
  rw [hval]
  exact ((hAω a b).sub (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun c _ => (hd c).mul (hBω a b c)))).add
    (tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun c' _ =>
      ((hd c).mul (hd c')).mul (hCω a b c c'))

omit [DecidableEq k] in
/-- The sample second-moment matrix converges a.s. to `E[x xᵀ]`. -/
lemma sampleGram_tendsto (x : ℕ → Ω → k → ℝ) (ε : ℕ → Ω → ℝ)
    (hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[μ] (fun ω => (x j ω, ε j ω)))
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) μ μ)
    (hxx : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleGram x n ω) atTop (𝓝 (secondMoment μ (x 0))) := by
  have h : ∀ᵐ ω ∂μ, ∀ a b, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i ω a * x i ω b) atTop
      (𝓝 (∫ ω, x 0 ω a * x 0 ω b ∂μ)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      slln_pair x ε hindep hident (f := fun p => p.1 a * p.1 b) (by fun_prop) (hxx a b)
  filter_upwards [h] with ω hω
  exact tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hω a b

/-- **Strong consistency of the HC0 sandwich**: `Sₙ⁻¹ Ŝₙ Sₙ⁻¹ → Q⁻¹ Ω Q⁻¹` almost surely. -/
theorem hc0Var_consistent [IsProbabilityMeasure μ] (x : ℕ → Ω → k → ℝ) (ε : ℕ → Ω → ℝ)
    (β : k → ℝ)
    (hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[μ] (fun ω => (x j ω, ε j ω)))
    (hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) μ μ)
    (hxx : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) μ)
    (hxε : ∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) μ)
    (hexo : ∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂μ = 0)
    (hrank : IsUnit (secondMoment μ (x 0)).det)
    (hεxx : ∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) μ)
    (hεxxx : ∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) μ)
    (hxxxx : ∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c') μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => hc0Var x (fun i ω => x i ω ⬝ᵥ β + ε i ω) n ω) atTop
      (𝓝 ((secondMoment μ (x 0))⁻¹ * robustMeat μ (x 0) (ε 0) * (secondMoment μ (x 0))⁻¹)) := by
  filter_upwards [hc0Meat_consistent x ε β hindep hident hxx hxε hexo hrank hεxx hεxxx hxxxx,
    sampleGram_tendsto x ε hindep hident hxx] with ω hM hS
  have hinv : Tendsto (fun n => (sampleGram x n ω)⁻¹) atTop (𝓝 (secondMoment μ (x 0))⁻¹) := by
    refine (continuousAt_matrix_inv _ ?_).tendsto.comp hS
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hrank.ne_zero
  have hmul := (continuous_fst.matrix_mul continuous_snd).tendsto _ |>.comp (hinv.prodMk_nhds hM)
  exact (continuous_fst.matrix_mul continuous_snd).tendsto _ |>.comp (hmul.prodMk_nhds hinv)

section Witness

/-- The i.i.d. `N(0, 1)` sequence on the infinite product space. -/
noncomputable abbrev gaussSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

lemma map_eval_gaussSeq (i : ℕ) : gaussSeq.map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i

lemma integrable_pow_gaussSeq (p : ℕ) : Integrable (fun ω : ℕ → ℝ => ω 0 ^ p) gaussSeq := by
  have h : Integrable (fun t : ℝ => t ^ p) (gaussSeq.map (fun ω => ω 0)) := by
    rw [map_eval_gaussSeq]
    exact integrable_pow_of_mem_interior_integrableExpSet (X := fun t : ℝ => t) (by simp) p
  exact (integrable_map_measure h.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp h

/-- **Non-vacuity.** With `εᵢ` i.i.d. `N(0, 1)` (coordinates of the infinite product space) and a
constant regressor `xᵢ = 1`, every hypothesis of `hc0Var_consistent` holds, `Q = E[x²] = 1` and
`Ω = E[ε²x²] = 1`; so the HC0 sandwich converges a.s. to `1`. (Homoskedastic, `k = 1`.) -/
theorem hc0_witness :
    let x : ℕ → (ℕ → ℝ) → Unit → ℝ := fun _ _ _ => 1
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
    (Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[gaussSeq] (fun ω => (x j ω, ε j ω))) ∧
    (∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) gaussSeq gaussSeq) ∧
    (∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) gaussSeq) ∧
    (∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) gaussSeq) ∧
    (∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂gaussSeq = 0) ∧
    IsUnit (secondMoment gaussSeq (x 0)).det ∧
    (∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) gaussSeq) ∧
    (∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) gaussSeq) ∧
    (∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c') gaussSeq) ∧
    secondMoment gaussSeq (x 0) = 1 ∧ robustMeat gaussSeq (x 0) (ε 0) = 1 ∧
    ∀ᵐ ω ∂gaussSeq, Tendsto (fun n => hc0Var x (fun i ω => x i ω ⬝ᵥ (0 : Unit → ℝ) + ε i ω) n ω)
      atTop (𝓝 1) := by
  intro x ε
  have hg : Measurable (fun t : ℝ => ((fun _ : Unit => (1 : ℝ)), t)) := by fun_prop
  have hind : iIndepFun (fun i ω => (fun t : ℝ => ((fun _ : Unit => (1 : ℝ)), t)) (ω i)) gaussSeq :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) fun _ => hg
  have h1 : Integrable (fun ω : ℕ → ℝ => ω 0) gaussSeq := by
    simpa using integrable_pow_gaussSeq 1
  have hmean : ∫ ω : ℕ → ℝ, ω 0 ∂gaussSeq = 0 := by
    rw [← integral_map (φ := fun ω : ℕ → ℝ => ω 0) (f := fun t : ℝ => t)
      (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable, map_eval_gaussSeq]
    exact integral_id_gaussianReal
  have hsq : ∫ ω : ℕ → ℝ, ω 0 ^ 2 ∂gaussSeq = 1 := by
    rw [← integral_map (μ := gaussSeq) (φ := fun ω : ℕ → ℝ => ω 0) (f := fun t : ℝ => t ^ 2)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), map_eval_gaussSeq]
    have := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    simp only [variance_id_gaussianReal, id, integral_id_gaussianReal, sub_zero,
      NNReal.coe_one] at this
    exact this.symm
  have hQ : secondMoment gaussSeq (x 0) = 1 := by
    ext a b; simp [secondMoment, x]
  have hW : robustMeat gaussSeq (x 0) (ε 0) = 1 := by
    ext a b; simp [robustMeat, x, ε, hsq]
  have hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[gaussSeq] (fun ω => (x j ω, ε j ω)) :=
    fun i j hij => hind.indepFun hij
  have hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω))
      gaussSeq gaussSeq := fun i => by
    have he : IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) gaussSeq gaussSeq :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [map_eval_gaussSeq, map_eval_gaussSeq]⟩
    exact he.comp hg
  have hxx : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) gaussSeq := fun _ _ =>
    integrable_const (1 * 1 : ℝ)
  have hxε : ∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) gaussSeq := fun _ => by
    simpa [x, ε] using h1
  have hexo : ∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂gaussSeq = 0 := fun _ => by
    simpa [x, ε] using hmean
  have hrank : IsUnit (secondMoment gaussSeq (x 0)).det := by
    rw [hQ, det_one]; exact isUnit_one
  have hεxx : ∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) gaussSeq :=
    fun _ _ => by simpa [x, ε] using integrable_pow_gaussSeq 2
  have hεxxx : ∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) gaussSeq :=
    fun _ _ _ => by simpa [x, ε] using h1
  have hxxxx : ∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c')
      gaussSeq := fun _ _ _ _ => integrable_const (1 * 1 * 1 * 1 : ℝ)
  refine ⟨hindep, hident, hxx, hxε, hexo, hrank, hεxx, hεxxx, hxxxx, hQ, hW, ?_⟩
  have := hc0Var_consistent x ε 0 hindep hident hxx hxε hexo hrank hεxx hεxxx hxxxx
  simpa [hQ, hW] using this

end Witness

end Econ.Asymptotics
