/-
# Spectral inversion and Parseval for a linear process

Hamilton, *Time Series Analysis* (1994), §6.1 (eqs. 6.1.14–6.1.15); Brockwell and Davis (1991),
§4.3–4.4 (Corollary 4.3.2, Theorem 4.4.1).

For `x_t = Σⱼ ψⱼ ε_{t−j}` with `Σ |ψⱼ| < ∞`, the autocovariance `γ = linAutocov σ² ψ` is
absolutely summable (`linAutocov_summable`, since `|γ(h)| ≤ |σ²| Σⱼ |ψⱼ| |ψ_{j+h}|`), so the
spectrum `s(ω) = (σ²/2π)|ψ(e^{−iω})|²` (`linProc_specOf`) determines `γ`:

* `linProc_inversion` : **`∫_{−π}^{π} (σ²/2π)|ψ(e^{−iω})|² cos(kω) dω = σ² Σⱼ ψⱼ ψ_{j+k}`** for
  every `k ∈ ℕ` (real form of `|ψ(e^{−iω})|²`).
* `linProc_parseval` : the case `k = 0`, **`(1/2π) ∫_{−π}^{π} |ψ(e^{−iω})|² dω = Σⱼ ψⱼ²`**
  (Parseval's identity for an absolutely summable sequence, with `σ² = 1`).
* `zeta_parseval_witness` : for `ψⱼ = 1/(j+1)²` with Rademacher noise, `γ` is the process's
  autocovariance and `γ(0) = ∫ s = Σ 1/(j+1)⁴ = π⁴/90`.
-/
module

public import EconLean.Econometrics.TimeSeries.LinearProcessSpectrum

@[expose] public section

namespace Econ.TimeSeries.MA

open Real Finset Econ.TimeSeries.YuleWalker

/-- The autocovariance tail of an absolutely summable linear process is absolutely summable. -/
lemma linAutocov_summable (σ2 : ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) :
    Summable fun h : ℕ => |linAutocov σ2 ψ ((h : ℤ) + 1)| := by
  refine ((summable_abs_cross hψ).mul_left |σ2|).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun h => ?_
  have hn : ((h : ℤ) + 1).natAbs = h + 1 := by omega
  have hrow : Summable fun j : ℕ => |ψ j| * |ψ (j + (h + 1))| :=
    (hψ.mul_right (∑' i, |ψ i|)).of_nonneg_of_le (fun j => by positivity) fun j =>
      mul_le_mul_of_nonneg_left (abs_le_tsum_abs hψ _) (abs_nonneg _)
  rw [linAutocov, hn, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hn' : Summable fun j : ℕ => ‖ψ j * ψ (j + (h + 1))‖ := by
    simpa only [Real.norm_eq_abs, abs_mul] using hrow
  have := norm_tsum_le_tsum_norm hn'
  simpa only [Real.norm_eq_abs, abs_mul] using this

/-- **Spectral inversion for a linear process.** -/
theorem linProc_inversion (σ2 : ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (k : ℕ) :
    ∫ ω in -π..π, σ2 / (2 * π) *
        ((∑' j : ℕ, ψ j * cos (j * ω)) ^ 2 + (∑' j : ℕ, ψ j * sin (j * ω)) ^ 2) *
        cos ((k : ℝ) * ω)
      = σ2 * ∑' j : ℕ, ψ j * ψ (j + k) := by
  have h := specOf_inversion _ (linAutocov_summable σ2 hψ) k
  simp_rw [linProc_specOf σ2 hψ] at h
  rw [h, linAutocov, Int.natAbs_natCast]

/-- **Parseval**: `(1/2π) ∫_{−π}^{π} |ψ(e^{−iω})|² dω = Σⱼ ψⱼ²`. -/
theorem linProc_parseval {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) :
    ∫ ω in -π..π, 1 / (2 * π) *
        ((∑' j : ℕ, ψ j * cos (j * ω)) ^ 2 + (∑' j : ℕ, ψ j * sin (j * ω)) ^ 2)
      = ∑' j : ℕ, ψ j ^ 2 := by
  have h := linProc_inversion 1 hψ 0
  simp only [CharP.cast_eq_zero, zero_mul, cos_zero, mul_one, add_zero, one_mul] at h
  rw [h]
  exact tsum_congr fun j => by ring

/-- `Σ_{j ≥ 0} 1/(j+1)⁴ = π⁴/90`. -/
lemma hasSum_inv_succ_pow_four : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simpa using h

/-- **Non-vacuity.** For `ψⱼ = 1/(j+1)²` with Rademacher noise (`σ² = 1`), `γ` is the
autocovariance of `x_t = Σⱼ ε_{t−j}/(j+1)²`, the variance equals the total spectral mass
`∫ s = γ(0)`, and `γ(0) = π⁴/90` (because `γ(0) = Σⱼ 1/(j+1)⁴`, `hasSum_inv_succ_pow_four`). -/
theorem zeta_parseval_witness :
    Autocov (WhiteNoise.coins ℤ)
      (linProc (fun j => 1 / ((j : ℝ) + 1) ^ 2) (fun t => WhiteNoise.rad t))
      (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) ∧
    ∫ ω in -π..π, specOf (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) ω
      = linAutocov 1 (fun j => 1 / ((j : ℝ) + 1) ^ 2) 0 ∧
    linAutocov 1 (fun j => 1 / ((j : ℝ) + 1) ^ 2) 0 = π ^ 4 / 90 := by
  have hψ : Summable fun j : ℕ => |1 / ((j : ℝ) + 1) ^ 2| := by
    have e : ∀ j : ℕ, |1 / ((j : ℝ) + 1) ^ 2| = 1 / ((j : ℝ) + 1) ^ 2 := fun j =>
      abs_of_nonneg (by positivity)
    simp_rw [e]
    exact hasSum_inv_succ_sq.summable
  refine ⟨(zeta_spec_witness).2.1, ?_, ?_⟩
  · have h := specOf_inversion _ (linAutocov_summable 1 hψ) 0
    simpa using h
  · rw [linAutocov, Int.natAbs_zero, one_mul]
    rw [← hasSum_inv_succ_pow_four.tsum_eq]
    exact tsum_congr fun j => by
      simp only [add_zero]
      have : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp

end Econ.TimeSeries.MA
