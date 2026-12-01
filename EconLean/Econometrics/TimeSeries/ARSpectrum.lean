/-
# The spectral density of an AR(1)

Hamilton, *Time Series Analysis* (1994), §6.1 (eq. for the AR(1) spectrum
`s(ω) = σ² / (2π (1 + φ² − 2φ cos ω))`); Brockwell and Davis (1991), §4.4.

For an even autocovariance `γ` with summable tail, the population spectrum is

  `s(ω) = (1/2π) (γ(0) + 2 Σ_{h ≥ 1} γ(h) cos(hω))`   (`specOf`),

the real form of `(1/2π) Σ_{h ∈ ℤ} γ(h) e^{−ihω}` (for a finite MA this is `maSpec`, which sums
over `|h| ≤ q` instead; the identification of the two is not stated here). `specOf` is only
meaningful for an even `γ` with summable tail; otherwise the `tsum` is `0` by convention.

* `hasSum_pow_cos` : `Σ_{n ≥ 0} aⁿ cos(nω) = (1 − a cos ω)/(1 − 2a cos ω + a²)` for `|a| < 1`
  (real part of the geometric series in `a e^{iω}`).
* `ar1_specOf` : **for the AR(1) autocovariances `γ(h) = σ² a^{|h|}/(1 − a²)`,
  `s(ω) = σ² / (2π (1 − 2a cos ω + a²))`**.
* `ar1_spec_witness` : for the causal AR(1) with `a = 1/2` and Rademacher noise
  (`ar1_causal_witness`), `s(ω) = 1/(2π (5/4 − cos ω))`, so `s(0) = 2/π` and `s(π) = 2/(9π)`
  (low frequencies dominate for `a > 0`).
-/
module

public import EconLean.Econometrics.TimeSeries.LinearProcessAutocov
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Econ.TimeSeries.MA

open Real Econ.TimeSeries.YuleWalker

/-- The spectrum `s(ω) = (1/2π) (γ(0) + 2 Σ_{h ≥ 1} γ(h) cos(hω))`. -/
noncomputable def specOf (γ : ℤ → ℝ) (ω : ℝ) : ℝ :=
  1 / (2 * π) * (γ 0 + 2 * ∑' h : ℕ, γ ((h : ℤ) + 1) * cos (((h : ℝ) + 1) * ω))

lemma one_sub_two_mul_cos_pos {a : ℝ} (ha : |a| < 1) (ω : ℝ) : 0 < 1 - 2 * a * cos ω + a ^ 2 := by
  have h1 : a * cos ω ≤ |a| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one ω))
  have h2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  nlinarith [abs_nonneg a]

/-- **`Σ aⁿ cos(nω) = (1 − a cos ω)/(1 − 2a cos ω + a²)`.** -/
theorem hasSum_pow_cos {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    HasSum (fun n : ℕ => a ^ n * cos (n * ω)) ((1 - a * cos ω) / (1 - 2 * a * cos ω + a ^ 2)) := by
  set z : ℂ := (a : ℂ) * Complex.exp ((ω : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact ha
  have hre : z.re = a * cos ω := by
    simp only [z, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : z.im = a * sin ω := by
    simp only [z, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hpow : ∀ n : ℕ, (z ^ n).re = a ^ n * cos (n * ω) := fun n => by
    have : z ^ n = ((a ^ n : ℝ) : ℂ) * Complex.exp (((n * ω : ℝ) : ℂ) * Complex.I) := by
      simp only [z, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hs := (hasSum_geometric_of_norm_lt_one hz).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, hpow] at hs
  convert hs using 1
  rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, hre, him]
  congr 1
  nlinarith [sin_sq_add_cos_sq ω]

/-- The tail `Σ_{h ≥ 0} a^{h+1} cos((h+1)ω) = (a cos ω − a²)/(1 − 2a cos ω + a²)`. -/
theorem tsum_pow_succ_cos {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    ∑' h : ℕ, a ^ (h + 1) * cos (((h : ℝ) + 1) * ω)
      = (a * cos ω - a ^ 2) / (1 - 2 * a * cos ω + a ^ 2) := by
  have hD := (one_sub_two_mul_cos_pos ha ω).ne'
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_cos ha ω)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, CharP.cast_eq_zero, zero_mul,
    cos_zero, mul_one, Nat.cast_add, Nat.cast_one] at h
  rw [h.tsum_eq, div_sub_one hD]
  congr 1
  ring

/-- **AR(1) spectrum**: `s(ω) = σ² / (2π (1 − 2a cos ω + a²))`. -/
theorem ar1_specOf (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    specOf (linAutocov σ2 fun j => a ^ j) ω = σ2 / (2 * π * (1 - 2 * a * cos ω + a ^ 2)) := by
  have hD := (one_sub_two_mul_cos_pos ha ω).ne'
  have h1 : 1 - a ^ 2 ≠ 0 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    linarith
  have hπ : π ≠ 0 := pi_ne_zero
  unfold specOf
  have hterm : ∀ h : ℕ, linAutocov σ2 (fun j => a ^ j) ((h : ℤ) + 1) * cos (((h : ℝ) + 1) * ω)
      = σ2 / (1 - a ^ 2) * (a ^ (h + 1) * cos (((h : ℝ) + 1) * ω)) := fun h => by
    rw [ar1_linAutocov σ2 ha, show ((h : ℤ) + 1) = ((h + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_pow_succ_cos ha, ar1_linAutocov σ2 ha]
  simp only [Int.natAbs_zero, pow_zero]
  field_simp
  ring

/-- The AR(1) spectrum is positive when `σ² > 0`. -/
theorem ar1_specOf_pos {σ2 : ℝ} (hσ : 0 < σ2) {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    0 < specOf (linAutocov σ2 fun j => a ^ j) ω := by
  rw [ar1_specOf σ2 ha]
  have := one_sub_two_mul_cos_pos ha ω
  positivity

/-- **Non-vacuity.** The causal AR(1) with `a = 1/2` and Rademacher noise has autocovariance
`linAutocov 1 (1/2)ʲ` (`ar1_causal_witness`) and spectrum `1/(2π(5/4 − cos ω))`; in particular
`s(0) = 2/π > s(π) = 2/(9π)`. -/
theorem ar1_spec_witness (ω : ℝ) :
    Autocov (WhiteNoise.coins ℤ) (linProc (fun j => (1 / 2 : ℝ) ^ j) (fun t => WhiteNoise.rad t))
      (linAutocov 1 fun j => (1 / 2 : ℝ) ^ j) ∧
    specOf (linAutocov 1 fun j => (1 / 2 : ℝ) ^ j) ω = 1 / (2 * π * (5 / 4 - cos ω)) ∧
    specOf (linAutocov 1 fun j => (1 / 2 : ℝ) ^ j) 0 = 2 / π ∧
    specOf (linAutocov 1 fun j => (1 / 2 : ℝ) ^ j) π = 2 / (9 * π) := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hπ : π ≠ 0 := pi_ne_zero
  refine ⟨ar1_causal_witness.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [ar1_specOf 1 ha]; congr 2; ring
  · rw [ar1_specOf 1 ha, cos_zero]; field_simp; ring
  · rw [ar1_specOf 1 ha, cos_pi]; field_simp; ring

end Econ.TimeSeries.MA
