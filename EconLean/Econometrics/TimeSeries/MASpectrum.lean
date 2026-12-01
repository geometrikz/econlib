/-
# The spectral density of a finite moving average

Hamilton, *Time Series Analysis* (1994), §6.1 (`s(ω) = (1/2π) Σ γⱼ e^{−iωj}`, and for an MA(q),
`s(ω) = (σ²/2π) θ(e^{−iω}) θ(e^{iω})`); Brockwell and Davis (1991), §4.3–4.4.

For the MA(q) `x_t = Σ_{j ≤ q} θⱼ ε_{t−j}` with autocovariance `γ = maAutocov σ² θ q`
(`MAAutocov.lean`), the population spectrum is

  `s(ω) = (1/2π) Σ_{|h| ≤ q} γ(h) cos(hω)`   (`maSpec`; `γ` is even, so this equals
  `(1/2π) Σ γ(h) e^{−ihω}`).

* `maAutocov_eq_double` : `γ(h) = σ² Σⱼ Σₖ θⱼ θₖ [k − j = h]` for every `h ∈ ℤ`.
* `maSpec_eq` : **`s(ω) = (σ²/2π) |θ(e^{−iω})|²`**, written in real form as
  `(σ²/2π) ((Σⱼ θⱼ cos jω)² + (Σⱼ θⱼ sin jω)²)`.
* `maSpec_nonneg` : `s(ω) ≥ 0` when `σ² ≥ 0`.
* `integral_maSpec` : **`∫_{−π}^{π} s(ω) dω = γ(0)`** (the variance is the total spectral mass).
**Notes.** `maSpec` is a formula in `θ`; it is the spectrum of the MA(q) process `maProc θ q ε`
when `θⱼ = 0` for `j > q` and `ε` is white noise, because then `maAutocov` is that process's
autocovariance (`ma_autocov`) and vanishes for `|h| > q` (`maAutocov_cutoff`), so the sum over
`|h| ≤ q` is the full sum over `ℤ`. Without that hypothesis `maSpec_eq` may fail. Only the real
form is proved; the complex forms `|θ(e^{−iω})|²` and `Σ γ(h) e^{−ihω}` are equal to it by
`|z|² = (Re z)² + (Im z)²` and evenness of `γ` but are not stated in Lean.
`integral_maSpec` needs no hypothesis on `θ`.

* `ma1_spec_witness` : the MA(1) `x_t = ε_t + b ε_{t−1}` with `σ² = 1` has
  `s(ω) = (1 + b² + 2b cos ω)/(2π)`; with Rademacher noise this is the spectrum of an actual
  stationary process (`ma1_witness`).
-/
module

public import EconLean.Econometrics.TimeSeries.MAAutocov
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Econ.TimeSeries.MA

open Finset Real Econ.TimeSeries.YuleWalker

/-- The double-sum form `D(h) = Σⱼ Σₖ θⱼ θₖ [k − j = h]`. -/
noncomputable def lagDouble (θ : ℕ → ℝ) (q : ℕ) (h : ℤ) : ℝ :=
  ∑ j ∈ range (q + 1), ∑ k ∈ range (q + 1),
    θ j * θ k * (if (k : ℤ) - j = h then 1 else 0)

lemma lagDouble_natCast (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (n : ℕ) :
    lagDouble θ q n = ∑ j ∈ range (q + 1), θ j * θ (j + n) := by
  unfold lagDouble
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (j + n)]
  · simp only [show ((j + n : ℕ) : ℤ) - j = n by push_cast; ring, ↓reduceIte, mul_one]
  · intro k _ hk
    have : ¬ ((k : ℤ) - j = n) := by omega
    simp only [this, ↓reduceIte, mul_zero]
  · intro hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [hq (j + n) (by omega)]
    simp

lemma lagDouble_neg (θ : ℕ → ℝ) (q : ℕ) (h : ℤ) : lagDouble θ q (-h) = lagDouble θ q h := by
  unfold lagDouble
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [show ((j : ℤ) - k = -h) ↔ ((k : ℤ) - j = h) by omega]
  ring

/-- **`γ(h) = σ² Σⱼ Σₖ θⱼ θₖ [k − j = h]`.** -/
theorem maAutocov_eq_double (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (h : ℤ) :
    maAutocov σ2 θ q h = σ2 * lagDouble θ q h := by
  unfold maAutocov
  rcases Int.natAbs_eq h with e | e
  · rw [e, lagDouble_natCast θ hq, Int.natAbs_natCast]
  · rw [e, lagDouble_neg, lagDouble_natCast θ hq, Int.natAbs_neg, Int.natAbs_natCast]

/-- The MA(q) spectrum `s(ω) = (1/2π) Σ_{|h| ≤ q} γ(h) cos(hω)`. -/
noncomputable def maSpec (σ2 : ℝ) (θ : ℕ → ℝ) (q : ℕ) (ω : ℝ) : ℝ :=
  1 / (2 * π) * ∑ h ∈ Icc (-(q : ℤ)) q, maAutocov σ2 θ q h * cos (h * ω)

lemma sum_lagDouble_cos (θ : ℕ → ℝ) (q : ℕ) (ω : ℝ) :
    ∑ h ∈ Icc (-(q : ℤ)) q, lagDouble θ q h * cos (h * ω)
      = ∑ j ∈ range (q + 1), ∑ k ∈ range (q + 1), θ j * θ k * cos (((k : ℤ) - j : ℤ) * ω) := by
  unfold lagDouble
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : (k : ℤ) - j ∈ Icc (-(q : ℤ)) q := by
    simp only [Finset.mem_range] at hj hk
    simp only [Finset.mem_Icc]; omega
  have : ∀ h : ℤ, θ j * θ k * (if (k : ℤ) - j = h then 1 else 0) * cos (h * ω)
      = if (k : ℤ) - j = h then θ j * θ k * cos (((k : ℤ) - j : ℤ) * ω) else 0 := fun h => by
    split_ifs with e
    · rw [e]; ring
    · ring
  simp_rw [this]
  rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]

/-- **The MA(q) spectrum is `(σ²/2π) |θ(e^{−iω})|²`.** -/
theorem maSpec_eq (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (ω : ℝ) :
    maSpec σ2 θ q ω = σ2 / (2 * π) *
      ((∑ j ∈ range (q + 1), θ j * cos (j * ω)) ^ 2 +
        (∑ j ∈ range (q + 1), θ j * sin (j * ω)) ^ 2) := by
  unfold maSpec
  simp_rw [maAutocov_eq_double σ2 θ hq, mul_assoc σ2]
  rw [← Finset.mul_sum, sum_lagDouble_cos]
  have hd : ∑ j ∈ range (q + 1), ∑ k ∈ range (q + 1), θ j * θ k * cos (((k : ℤ) - j : ℤ) * ω)
      = (∑ j ∈ range (q + 1), θ j * cos (j * ω)) ^ 2 +
        (∑ j ∈ range (q + 1), θ j * sin (j * ω)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (((k : ℤ) - j : ℤ) : ℝ) * ω = k * ω - j * ω := by push_cast; ring
    rw [this, cos_sub]
    ring
  rw [hd]
  ring

/-- **Nonnegativity.** -/
theorem maSpec_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0)
    (ω : ℝ) : 0 ≤ maSpec σ2 θ q ω := by
  rw [maSpec_eq σ2 θ hq]
  have : 0 < 2 * π := by positivity
  positivity

/-- `∫_{−π}^{π} cos(hω) dω = 2π [h = 0]` for integer `h`. -/
lemma integral_cos_int (h : ℤ) :
    ∫ ω in -π..π, cos (h * ω) = if h = 0 then 2 * π else 0 := by
  split_ifs with e
  · subst e; simp; ring
  · have hne : (h : ℝ) ≠ 0 := by exact_mod_cast e
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hne, integral_cos]
    rw [show (h : ℝ) * π = (h : ℤ) * π from rfl, show (h : ℝ) * -π = ((-h : ℤ) : ℝ) * π by
      push_cast; ring, sin_int_mul_pi, sin_int_mul_pi]
    simp

/-- **Total spectral mass**: `∫_{−π}^{π} s(ω) dω = γ(0)`. -/
theorem integral_maSpec (σ2 : ℝ) (θ : ℕ → ℝ) (q : ℕ) :
    ∫ ω in -π..π, maSpec σ2 θ q ω = maAutocov σ2 θ q 0 := by
  unfold maSpec
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun h _ => (show Continuous fun x : ℝ => maAutocov σ2 θ q h * cos (h * x) by
      fun_prop).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_int, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Icc (-(q : ℤ)) q) 0]; simp only [Finset.mem_Icc, Left.neg_nonpos_iff, Nat.cast_nonneg, and_self, ↓reduceIte]
  have : (2 * π) ≠ 0 := by positivity
  field_simp

/-- **Non-vacuity: MA(1).** With Rademacher noise (`σ² = 1`), `x_t = ε_t + b ε_{t−1}` has
autocovariance `maAutocov` (from `ma1_witness`), its spectrum is
`s(ω) = (1 + b² + 2b cos ω)/(2π)`, and it integrates to `γ(0) = 1 + b²`. -/
theorem ma1_spec_witness (b : ℝ) (ω : ℝ) :
    Autocov (WhiteNoise.coins ℤ)
      (maProc (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1
        (fun t => WhiteNoise.rad t))
      (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1) ∧
    maSpec 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 ω
      = (1 + b ^ 2 + 2 * b * cos ω) / (2 * π) ∧
    ∫ ω in -π..π, maSpec 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 ω
      = 1 + b ^ 2 := by
  have hq : ∀ j, 1 < j → (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) = 0 := fun j hj => by
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  refine ⟨(ma1_witness b).2.1, ?_, ?_⟩
  · rw [maSpec_eq 1 _ hq]
    simp [Finset.sum_range_succ]
    have := sin_sq_add_cos_sq ω
    field_simp
    nlinarith [this]
  · rw [integral_maSpec]
    exact (ma1_witness b).2.2.1

end Econ.TimeSeries.MA
