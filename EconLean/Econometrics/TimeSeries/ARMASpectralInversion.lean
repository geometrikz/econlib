/-
# Spectral inversion for AR(1) and ARMA(1,1)

Hamilton, *Time Series Analysis* (1994), §6.1 (eq. 6.1.15, `γₖ = ∫_{−π}^{π} s(ω) e^{iωk} dω`);
Brockwell and Davis (1991), §4.3 (Corollary 4.3.2) for the inversion formula and §4.4
(Theorem 4.4.2) for the ARMA spectral densities.

For an autocovariance `γ` with `Σ_{h ≥ 1} |γ(h)| < ∞`, the spectrum
`s(ω) = (1/2π)(γ(0) + 2 Σ_{h ≥ 1} γ(h) cos(hω))` (`specOf`) determines `γ`:

* `specOf_inversion` : **`∫_{−π}^{π} s(ω) cos(kω) dω = γ(k)` for every `k ∈ ℕ`**. The cosine
  series converges uniformly (Weierstrass M-test), so it may be integrated term by term
  (dominated convergence), and cosine orthogonality (`integral_cos_mul_cos`) picks out `γ(k)`.
  Only `k ≥ 0` is stated; `specOf` reads only `γ(h)` for `h ≥ 0`, so for an even `γ` this
  covers every lag. Only the cosine form is proved; the complex form `∫ s(ω) e^{iωk} dω = γ(k)`
  would also need `∫ s(ω) sin(kω) dω = 0`, which holds because `s` is even in `ω` but is not
  stated here.
* `ar1_inversion` : for the causal AR(1), `∫ s(ω) cos(kω) dω = σ² aᵏ/(1 − a²)`, and so the
  classical integral **`∫_{−π}^{π} cos(kω)/(1 − 2a cos ω + a²) dω = 2π aᵏ/(1 − a²)`**
  (`integral_cos_div_poisson`, for `|a| < 1`).
* `arma11_inversion` : for the causal ARMA(1,1) `x_t = a x_{t−1} + ε_t + b ε_{t−1}` (MA sign `+b`),
  the spectrum
  `σ²(1 + 2b cos ω + b²)/(2π(1 − 2a cos ω + a²))` integrates against `cos((n+1)ω)` to
  `σ² aⁿ (a + b)(1 + ab)/(1 − a²)` and against `1` to `σ²(1 + 2ab + b²)/(1 − a²)`.
* `ar1_inversion_witness` : for the causal AR(1) with `a = 1/2` and Rademacher noise,
  `∫ cos(kω)/(2π(5/4 − cos ω)) dω = (4/3)(1/2)ᵏ`, the process's autocovariance.
* `arma11_inversion_witness` : for the causal ARMA(1,1) with `a = 1/2`, `b = 1` and Rademacher
  noise, `∫ s(ω) cos ω dω = γ(1) = 3` and `∫ s = γ(0) = 4`.
-/
module

public import EconLean.Econometrics.TimeSeries.ARMASpectrum
public import EconLean.Econometrics.TimeSeries.MASpectralInversion
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Econ.TimeSeries.MA

open Real Econ.TimeSeries.YuleWalker

/-- `∫_{−π}^{π} cos((n+1)ω) cos(kω) dω = π [n + 1 = k]` for `n, k ∈ ℕ`. -/
lemma integral_cos_succ_mul_cos (n k : ℕ) :
    ∫ ω in -π..π, cos (((n : ℝ) + 1) * ω) * cos ((k : ℝ) * ω)
      = if n + 1 = k then π else 0 := by
  have h := integral_cos_mul_cos ((n + 1 : ℕ) : ℤ) (k : ℤ)
  push_cast at h
  rw [h]
  have e2 : ¬ ((n : ℤ) + 1 = -(k : ℤ)) := by omega
  by_cases e : n + 1 = k
  · have e1 : (n : ℤ) + 1 = k := by exact_mod_cast e
    simp only [e2, ↓reduceIte]; simp only [e1, e, ↓reduceIte]; ring
  · have e1 : ¬ ((n : ℤ) + 1 = k) := by omega
    simp only [e1, e2, e, ↓reduceIte]; ring

/-- **Spectral inversion**: if `Σ_{h ≥ 1} |γ(h)| < ∞` then `∫_{−π}^{π} s(ω) cos(kω) dω = γ(k)`
for every `k ∈ ℕ`. -/
theorem specOf_inversion (γ : ℤ → ℝ) (hγ : Summable fun h : ℕ => |γ ((h : ℤ) + 1)|) (k : ℕ) :
    ∫ ω in -π..π, specOf γ ω * cos ((k : ℝ) * ω) = γ k := by
  set F : ℕ → ℝ → ℝ := fun n ω => γ ((n : ℤ) + 1) * cos (((n : ℝ) + 1) * ω) with hF
  set T : ℝ → ℝ := fun ω => ∑' n : ℕ, F n ω with hT
  have hFb : ∀ n ω, ‖F n ω‖ ≤ |γ ((n : ℤ) + 1)| := fun n ω => by
    simp only [hF, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hTc : Continuous T := continuous_tsum (fun n => by simp only [hF]; fun_prop) hγ hFb
  -- term-by-term integration of `T ω cos(kω)`
  have hsum : HasSum (fun n => ∫ ω in -π..π, F n ω * cos ((k : ℝ) * ω))
      (∫ ω in -π..π, T ω * cos ((k : ℝ) * ω)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |γ ((n : ℤ) + 1)|) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (show Continuous fun ω => F n ω * cos ((k : ℝ) * ω) by
        simp only [hF]; fun_prop).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ fun ω _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact abs_cos_le_one _) |>.trans (hFb n ω)
    · exact MeasureTheory.ae_of_all _ fun _ _ => hγ
    · exact intervalIntegrable_const
    · refine MeasureTheory.ae_of_all _ fun ω _ => ?_
      exact ((hγ.of_norm_bounded (hFb · ω)).hasSum).mul_right _
  have hterm : ∀ n, ∫ ω in -π..π, F n ω * cos ((k : ℝ) * ω)
      = if n + 1 = k then π * γ k else 0 := fun n => by
    simp only [hF, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_cos_succ_mul_cos]
    split_ifs with e
    · rw [← e]; push_cast; ring
    · ring
  simp_rw [hterm] at hsum
  have hTint : ∫ ω in -π..π, T ω * cos ((k : ℝ) * ω) = if k = 0 then 0 else π * γ k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [show ∀ n : ℕ, ¬ (n + 1 = 0) from fun n => by omega, ↓reduceIte] at hsum
      simpa using hsum.unique hasSum_zero
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h2 : HasSum (fun n : ℕ => if n + 1 = m + 1 then π * γ ((m + 1 : ℕ) : ℤ) else 0)
          (π * γ ((m + 1 : ℕ) : ℤ)) := by
        have := hasSum_ite_eq m (π * γ ((m + 1 : ℕ) : ℤ))
        convert this using 2 with n
        simp only [Nat.add_right_cancel_iff]
      rw [hsum.unique h2]; simp
  have hrw : (fun ω => specOf γ ω * cos ((k : ℝ) * ω))
      = fun ω => 1 / (2 * π) * (γ 0 * cos ((k : ℝ) * ω) + 2 * (T ω * cos ((k : ℝ) * ω))) := by
    funext ω; simp only [specOf, hT, hF]; ring
  have c1 : Continuous fun ω => γ 0 * cos ((k : ℝ) * ω) := by fun_prop
  have c2 : Continuous fun ω => 2 * (T ω * cos ((k : ℝ) * ω)) := by fun_prop
  rw [hrw, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hTint]
  have hc := integral_cos_int (k : ℤ)
  push_cast at hc
  rw [hc]
  have hπ : π ≠ 0 := pi_ne_zero
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; field_simp
  · have : (k : ℤ) ≠ 0 := by omega
    simp only [this, show k ≠ 0 by omega, ↓reduceIte]
    field_simp; ring

/-- The AR(1) autocovariance tail is absolutely summable. -/
lemma ar1_summable (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) :
    Summable fun h : ℕ => |linAutocov σ2 (fun j => a ^ j) ((h : ℤ) + 1)| := by
  have e : ∀ h : ℕ, |linAutocov σ2 (fun j => a ^ j) ((h : ℤ) + 1)|
      = |σ2 / (1 - a ^ 2) * a| * |a| ^ h := fun h => by
    rw [ar1_linAutocov σ2 ha, show ((h : ℤ) + 1) = ((h + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast, ← abs_pow, ← abs_mul]
    congr 1; ring
  simp_rw [e]
  exact (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left _

/-- **AR(1) inversion**: `∫ s(ω) cos(kω) dω = σ² aᵏ/(1 − a²)`. -/
theorem ar1_inversion (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (k : ℕ) :
    ∫ ω in -π..π, σ2 / (2 * π * (1 - 2 * a * cos ω + a ^ 2)) * cos ((k : ℝ) * ω)
      = σ2 * (a ^ k / (1 - a ^ 2)) := by
  have := specOf_inversion _ (ar1_summable σ2 ha) k
  simp_rw [ar1_specOf σ2 ha] at this
  rw [this, ar1_linAutocov σ2 ha, Int.natAbs_natCast]

/-- **A classical integral**: `∫_{−π}^{π} cos(kω)/(1 − 2a cos ω + a²) dω = 2π aᵏ/(1 − a²)`
for `|a| < 1`. -/
theorem integral_cos_div_poisson {a : ℝ} (ha : |a| < 1) (k : ℕ) :
    ∫ ω in -π..π, cos ((k : ℝ) * ω) / (1 - 2 * a * cos ω + a ^ 2)
      = 2 * π * a ^ k / (1 - a ^ 2) := by
  have h := ar1_inversion (2 * π) ha k
  have hπ : π ≠ 0 := pi_ne_zero
  have hrw : (fun ω => 2 * π / (2 * π * (1 - 2 * a * cos ω + a ^ 2)) * cos ((k : ℝ) * ω))
      = fun ω => cos ((k : ℝ) * ω) / (1 - 2 * a * cos ω + a ^ 2) := by
    funext ω
    have hD := (one_sub_two_mul_cos_pos ha ω).ne'
    field_simp
  rw [hrw] at h
  rw [h]; ring

/-- The ARMA(1,1) autocovariance tail is absolutely summable. -/
lemma arma11_summable (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    Summable fun h : ℕ =>
      |linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ((h : ℤ) + 1)| := by
  have e : ∀ h : ℕ,
      |linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ((h : ℤ) + 1)|
      = |σ2 * ((a + b) * (1 + a * b)) / (1 - a ^ 2)| * |a| ^ h := fun h => by
    rw [show ((h : ℤ) + 1) = ((h + 1 : ℕ) : ℤ) by push_cast; ring,
      arma11_linAutocov_succ σ2 ha, ← abs_pow, ← abs_mul]
    congr 1; ring
  simp_rw [e]
  exact (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left _

/-- **ARMA(1,1) inversion**: the spectrum `σ²(1 + 2b cos ω + b²)/(2π(1 − 2a cos ω + a²))`
returns `γ(0) = σ²(1 + 2ab + b²)/(1 − a²)` and `γ(n+1) = σ² aⁿ (a+b)(1+ab)/(1 − a²)`. -/
theorem arma11_inversion (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    (∫ ω in -π..π, σ2 * (1 + 2 * b * cos ω + b ^ 2) / (2 * π * (1 - 2 * a * cos ω + a ^ 2)))
      = σ2 * ((1 + 2 * a * b + b ^ 2) / (1 - a ^ 2)) ∧
    ∀ n : ℕ, ∫ ω in -π..π, σ2 * (1 + 2 * b * cos ω + b ^ 2) /
        (2 * π * (1 - 2 * a * cos ω + a ^ 2)) * cos (((n + 1 : ℕ) : ℝ) * ω)
      = σ2 * (a ^ n * ((a + b) * (1 + a * b)) / (1 - a ^ 2)) := by
  have hinv := specOf_inversion _ (arma11_summable σ2 ha b)
  simp_rw [arma11_specOf σ2 ha b] at hinv
  refine ⟨?_, fun n => ?_⟩
  · have h0 := hinv 0
    simp only [CharP.cast_eq_zero, zero_mul, cos_zero, mul_one] at h0
    rw [h0, arma11_linAutocov_zero σ2 ha b]
  · rw [hinv (n + 1), arma11_linAutocov_succ σ2 ha b]

/-- **Non-vacuity.** The causal AR(1) with `a = 1/2` and Rademacher noise has autocovariance
`γ = linAutocov 1 (1/2)ʲ` (`ar1_causal_witness`), its spectrum is `1/(2π(5/4 − cos ω))`, and
integrating that spectrum against `cos(kω)` returns `γ(k) = (4/3)(1/2)ᵏ`; e.g. `γ(1) = 2/3`. -/
theorem ar1_inversion_witness (k : ℕ) :
    Autocov (WhiteNoise.coins ℤ) (linProc (fun j => (1 / 2 : ℝ) ^ j) (fun t => WhiteNoise.rad t))
      (linAutocov 1 fun j => (1 / 2 : ℝ) ^ j) ∧
    ∫ ω in -π..π, 1 / (2 * π * (5 / 4 - cos ω)) * cos ((k : ℝ) * ω)
      = linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) k ∧
    linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) k = 4 / 3 * (1 / 2) ^ k ∧
    ∫ ω in -π..π, 1 / (2 * π * (5 / 4 - cos ω)) * cos ω = 2 / 3 := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hs : ∀ ω : ℝ, 1 / (2 * π * (5 / 4 - cos ω))
      = 1 / (2 * π * (1 - 2 * (1 / 2) * cos ω + (1 / 2) ^ 2)) := fun ω => by
    congr 2; ring
  have hγ : linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) k = 4 / 3 * (1 / 2) ^ k := by
    rw [ar1_linAutocov 1 ha, Int.natAbs_natCast]; ring
  refine ⟨ar1_causal_witness.2.2.2.2.1, ?_, hγ, ?_⟩
  · simp_rw [hs]; rw [ar1_inversion 1 ha k, ar1_linAutocov 1 ha, Int.natAbs_natCast]
  · have h1 := ar1_inversion 1 ha 1
    simp only [Nat.cast_one, one_mul] at h1
    simp_rw [hs]; rw [h1]; norm_num

/-- **Non-vacuity: ARMA(1,1).** For `a = 1/2`, `b = 1` and Rademacher noise, the causal solution
has autocovariance `γ = linAutocov 1 ψ` (`arma11_causal_witness`), and its spectrum
`(2 + 2 cos ω)/(2π(5/4 − cos ω))` integrates to `γ(0) = 4` and against `cos ω` to `γ(1) = 3`. -/
theorem arma11_inversion_witness :
    Autocov (WhiteNoise.coins ℤ)
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0)) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0))) ∧
    (∫ ω in -π..π, (2 + 2 * cos ω) / (2 * π * (5 / 4 - cos ω)))
      = linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0)) 0 ∧
    (∫ ω in -π..π, (2 + 2 * cos ω) / (2 * π * (5 / 4 - cos ω)) * cos ω)
      = linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0)) 1 ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0)) 0 = 4 ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0)) 1 = 3 := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hs : ∀ ω : ℝ, (2 + 2 * cos ω) / (2 * π * (5 / 4 - cos ω))
      = 1 * (1 + 2 * 1 * cos ω + 1 ^ 2) / (2 * π * (1 - 2 * (1 / 2) * cos ω + (1 / 2) ^ 2)) :=
    fun ω => by congr 1 <;> ring
  have g0 := arma11_linAutocov_zero 1 ha 1
  have g1 := arma11_linAutocov_succ 1 ha 1 0
  rw [← arma11_psiW_closed] at g0 g1
  push_cast at g1
  obtain ⟨i0, i1⟩ := arma11_inversion 1 ha 1
  have i1' := i1 0
  push_cast at i1'
  simp only [one_mul] at i1'
  refine ⟨(arma11_causal_witness 1).2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · simp_rw [hs]; rw [i0, g0]
  · simp_rw [hs]; simp only [one_mul]; rw [i1', g1]; norm_num
  · rw [g0]; norm_num
  · rw [g1]; norm_num

end Econ.TimeSeries.MA
