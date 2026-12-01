/-
# Spectra: `specOf` versus `maSpec`, and the ARMA(1, 1) spectrum

Hamilton, *Time Series Analysis* (1994), §6.1 (the ARMA spectrum
`s(ω) = (σ²/2π) θ(e^{−iω})θ(e^{iω}) / (φ(e^{−iω})φ(e^{iω}))`); Brockwell and Davis (1991), §4.4.

* `sum_Icc_even` : for even `f : ℤ → ℝ`, `Σ_{|h| ≤ q} f(h) = f(0) + 2 Σ_{h < q} f(h+1)`.
* `specOf_eq_maSpec` : **for the MA(q) autocovariance (with `θⱼ = 0` for `j > q`), the general
  spectrum `specOf` of `ARSpectrum.lean` equals `maSpec`** of `MASpectrum.lean`.
* `hasSum_pow_sin`, `hasSum_pow_cos_succ` : `Σ aʰ sin(hω) = a sin ω / D` and
  `Σ aʰ cos((h+1)ω) = (cos ω − a)/D`, `D = 1 − 2a cos ω + a²`, for `|a| < 1`.
* `arma11_specOf` : **ARMA(1, 1) spectrum** `s(ω) = σ² (1 + 2b cos ω + b²) / (2π D)`, from the
  ARMA(1, 1) autocovariances (`arma11_linAutocov_zero`, `arma11_linAutocov_succ`).
* `arma11_psiW_specOf` : the same with the weights written as `psiW` (the ψ-recursion for
  `x_t = a x_{t−1} + ε_t + b ε_{t−1}`; sign convention `+b`, not Box–Jenkins `−θ`).
* `arma11_specOf_cancel` : a consistency check: with `b = −a` the weights are `δ₀` (white
  noise), and the general formula gives `s(ω) = σ²/(2π)`.
* `arma11_spec_witness` : for the causal ARMA(1, 1) with `a = 1/2` and Rademacher noise
  (`arma11_causal_witness`), the autocovariance is that of an actual stationary process and
  `s(ω) = (1 + 2b cos ω + b²)/(2π(5/4 − cos ω))`.
-/
module

public import EconLean.Econometrics.TimeSeries.ARSpectrum
public import EconLean.Econometrics.TimeSeries.MASpectrum
public import EconLean.Econometrics.TimeSeries.ARMAAutocov

@[expose] public section

namespace Econ.TimeSeries.MA

open Real Finset Econ.TimeSeries.YuleWalker

/-- **Folding a symmetric sum.** -/
lemma sum_Icc_even (f : ℤ → ℝ) (hf : ∀ h, f (-h) = f h) (q : ℕ) :
    ∑ h ∈ Icc (-(q : ℤ)) q, f h = f 0 + 2 * ∑ h ∈ range q, f ((h : ℤ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hset : Icc (-((q + 1 : ℕ) : ℤ)) ((q + 1 : ℕ) : ℤ)
        = insert ((q : ℤ) + 1) (insert (-((q : ℤ) + 1)) (Icc (-(q : ℤ)) q)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hn1 : ((q : ℤ) + 1) ∉ insert (-((q : ℤ) + 1)) (Icc (-(q : ℤ)) q) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : -((q : ℤ) + 1) ∉ Icc (-(q : ℤ)) q := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hn1, Finset.sum_insert hn2, ih, Finset.sum_range_succ, hf]
    ring

/-- **`specOf` agrees with `maSpec` for an MA(q).** -/
theorem specOf_eq_maSpec (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (ω : ℝ) :
    specOf (maAutocov σ2 θ q) ω = maSpec σ2 θ q ω := by
  unfold specOf maSpec
  rw [sum_Icc_even (fun h : ℤ => maAutocov σ2 θ q h * cos (h * ω)) (fun h => by
    simp only [Int.cast_neg, neg_mul, cos_neg]; simp [maAutocov, Int.natAbs_neg]) q]
  have htail : ∑' h : ℕ, maAutocov σ2 θ q ((h : ℤ) + 1) * cos (((h : ℝ) + 1) * ω)
      = ∑ h ∈ range q, maAutocov σ2 θ q ((h : ℤ) + 1) * cos (((h : ℝ) + 1) * ω) := by
    refine tsum_eq_sum fun h hh => ?_
    simp only [Finset.mem_range, not_lt] at hh
    rw [maAutocov_cutoff σ2 θ hq (by rw [abs_of_nonneg (by positivity)]; omega), zero_mul]
  rw [htail]
  simp only [Int.cast_zero, zero_mul, cos_zero, mul_one, Int.cast_add, Int.cast_natCast,
    Int.cast_one]

/-- **`Σ aʰ sin(hω) = a sin ω / D`.** -/
theorem hasSum_pow_sin {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    HasSum (fun n : ℕ => a ^ n * sin (n * ω)) (a * sin ω / (1 - 2 * a * cos ω + a ^ 2)) := by
  set z : ℂ := (a : ℂ) * Complex.exp ((ω : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact ha
  have hre : z.re = a * cos ω := by
    simp only [z, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : z.im = a * sin ω := by
    simp only [z, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hpow : ∀ n : ℕ, (z ^ n).im = a ^ n * sin (n * ω) := fun n => by
    have : z ^ n = ((a ^ n : ℝ) : ℂ) * Complex.exp (((n * ω : ℝ) : ℂ) * Complex.I) := by
      simp only [z, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hs := (hasSum_geometric_of_norm_lt_one hz).mapL Complex.imCLM
  simp only [Complex.imCLM_apply, hpow] at hs
  convert hs using 1
  rw [Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, hre, him, neg_div, ← neg_div]
  congr 1
  · ring
  · nlinarith [sin_sq_add_cos_sq ω]

/-- **`Σ aʰ cos((h+1)ω) = (cos ω − a)/D`.** -/
theorem hasSum_pow_cos_succ {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    HasSum (fun n : ℕ => a ^ n * cos (((n : ℝ) + 1) * ω))
      ((cos ω - a) / (1 - 2 * a * cos ω + a ^ 2)) := by
  have hD := (one_sub_two_mul_cos_pos ha ω).ne'
  have h := ((hasSum_pow_cos ha ω).mul_right (cos ω)).sub ((hasSum_pow_sin ha ω).mul_right (sin ω))
  convert h using 1
  · funext n
    rw [show ((n : ℝ) + 1) * ω = n * ω + ω by ring, cos_add]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
    congr 1
    linear_combination a * sin_sq_add_cos_sq ω

/-- **ARMA(1, 1) spectrum** `s(ω) = σ² (1 + 2b cos ω + b²) / (2π (1 − 2a cos ω + a²))`. -/
theorem arma11_specOf (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) (ω : ℝ) :
    specOf (linAutocov σ2 fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ω
      = σ2 * (1 + 2 * b * cos ω + b ^ 2) / (2 * π * (1 - 2 * a * cos ω + a ^ 2)) := by
  have hD := (one_sub_two_mul_cos_pos ha ω).ne'
  have h1 : 1 - a ^ 2 ≠ 0 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    linarith
  have hπ : π ≠ 0 := pi_ne_zero
  unfold specOf
  have hterm : ∀ h : ℕ, linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b))
      ((h : ℤ) + 1) * cos (((h : ℝ) + 1) * ω)
      = σ2 * ((a + b) * (1 + a * b)) / (1 - a ^ 2) * (a ^ h * cos (((h : ℝ) + 1) * ω)) :=
    fun h => by
      rw [show ((h : ℤ) + 1) = ((h + 1 : ℕ) : ℤ) by push_cast; ring,
        arma11_linAutocov_succ σ2 ha b h]
      ring
  simp_rw [hterm]
  rw [tsum_mul_left, (hasSum_pow_cos_succ ha ω).tsum_eq, arma11_linAutocov_zero σ2 ha b]
  field_simp
  ring

/-- **Cancellation**: with `b = −a`, `s(ω) = σ²/(2π)`. -/
theorem arma11_specOf_cancel (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (ω : ℝ) :
    specOf (linAutocov σ2 fun j => if j = 0 then 1 else a ^ (j - 1) * (a + -a)) ω
      = σ2 / (2 * π) := by
  have hD := (one_sub_two_mul_cos_pos ha ω).ne'
  have hπ : π ≠ 0 := pi_ne_zero
  rw [arma11_specOf σ2 ha (-a)]
  field_simp
  ring

/-- **ARMA(1, 1) spectrum in terms of `psiW`.** -/
theorem arma11_psiW_specOf (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b ω : ℝ) :
    specOf (linAutocov σ2 (ARMA.psiW (p := 0) (fun _ => a)
        (fun j => if j = 0 then 1 else if j = 1 then b else 0))) ω
      = σ2 * (1 + 2 * b * cos ω + b ^ 2) / (2 * π * (1 - 2 * a * cos ω + a ^ 2)) := by
  rw [arma11_psiW_closed, arma11_specOf σ2 ha b]

/-- **Non-vacuity.** For `a = 1/2` and any `b`, the causal ARMA(1, 1) with Rademacher noise has
autocovariance `linAutocov 1 ψ` (`arma11_causal_witness`), and its spectrum is
`(1 + 2b cos ω + b²)/(2π(5/4 − cos ω))`. -/
theorem arma11_spec_witness (b ω : ℝ) :
    (∀ ω', ARMA.IsARMA 0 (p := 0) (fun _ => (1 / 2 : ℝ))
      (fun t => ∑' j : ℕ, (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) *
        WhiteNoise.rad (t - j) ω')
      (fun t => linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) (fun t => WhiteNoise.rad t) t ω')) ∧
    Autocov (WhiteNoise.coins ℤ)
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0))) ∧
    specOf (linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0))) ω
      = (1 + 2 * b * cos ω + b ^ 2) / (2 * π * (5 / 4 - cos ω)) := by
  refine ⟨(arma11_causal_witness b).2.2.1, (arma11_causal_witness b).2.2.2.2.1, ?_⟩
  rw [arma11_psiW_closed, arma11_specOf 1 (by norm_num) b]
  congr 1
  · ring
  · ring

end Econ.TimeSeries.MA
