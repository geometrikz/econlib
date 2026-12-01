/-
# The autocorrelation function

Hamilton, *Time Series Analysis* (1994), §3.1 (eq. 3.1.13: `ρⱼ = γⱼ/γ₀`, `|ρⱼ| ≤ 1`), §3.4
(AR(1): `ρⱼ = φʲ`; AR(2): `ρ₁ = φ₁/(1 − φ₂)`, `ρⱼ = φ₁ρⱼ₋₁ + φ₂ρⱼ₋₂`) and §3.5 (ARMA(1, 1)).

* `autocov_abs_le` : for any second-moment stationary process (`Autocov`) with integrable
  products, **`|γ(h)| ≤ γ(0)`** (from `E[(x_h ± x_0)²] ≥ 0`).
* `acf` (`ρ(h) = γ(h)/γ(0)`), `acf_abs_le_one`, `acf_zero`, `acf_neg`.
* `linAutocov_zero_ge` : `σ² ψ₀² ≤ γ(0)` for a linear process with `σ² ≥ 0`.
* `ar1_acf` : `ρ(h) = a^{|h|}`; `arma11_acf_succ` :
  `ρ(n+1) = aⁿ (a + b)(1 + ab)/(1 + 2ab + b²)`.
* `ar_causal_acf_rec` : for the causal AR(p+1), **`ρ(h) = Σⱼ φⱼ ρ(h − 1 − j)` for `h ≥ 1`**
  (Yule–Walker divided by `γ(0)`; for AR(2) this gives `ρ₁ = φ₁ + φ₂ρ₁`, i.e. `ρ₁ = φ₁/(1 − φ₂)`).
* `ar2_lagPoly_roots`, `ar2_acf_witness` : the AR(2) `x_t = (5/6) x_{t−1} − (1/6) x_{t−2} + ε_t`
  (lag polynomial `(1 − z/2)(1 − z/3)`) with Rademacher noise is causal, and its Yule–Walker
  equations give `ρ(1) = 5/7`, `ρ(2) = 3/7`.

**Notes.** `Autocov` records uncentred moments `E[x_t x_s]`, so `acf` is Hamilton's `ρ` when the
process has mean zero (true for the linear processes here, `linProc_mean`). `linAutocov_zero_ge`,
`ar1_acf` and `arma11_acf_succ` are statements about the formula `linAutocov`; that it is the
autocovariance of the process is `linProc_autocov` / `arma_causal_autocov`.
-/
module

public import EconLean.Econometrics.TimeSeries.ARYuleWalkerCausal

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **`|γ(h)| ≤ γ(0)`** for a second-moment stationary process. -/
theorem autocov_abs_le {x : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hγ : Autocov μ x γ)
    (hxx : ∀ t s, Integrable (fun ω => x t ω * x s ω) μ) (h : ℤ) : |γ h| ≤ γ 0 := by
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → 0 ≤ 2 * γ 0 + 2 * c * γ h := fun c hc => by
    have hnn : 0 ≤ ∫ ω, (x h ω + c * x 0 ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (x h ω + c * x 0 ω) ^ 2) = fun ω =>
        x h ω * x h ω + (2 * c) * (x h ω * x 0 ω) + c ^ 2 * (x 0 ω * x 0 ω) := by
      funext ω; ring
    have i2 : Integrable (fun ω => (2 * c) * (x h ω * x 0 ω)) μ := (hxx h 0).const_mul _
    have i3 : Integrable (fun ω => c ^ 2 * (x 0 ω * x 0 ω)) μ := (hxx 0 0).const_mul _
    have i12 : Integrable (fun ω => x h ω * x h ω + (2 * c) * (x h ω * x 0 ω)) μ :=
      (hxx h h).add i2
    rw [hexp, integral_add i12 i3, integral_add (hxx h h) i2, integral_const_mul,
      integral_const_mul, hγ, hγ, hγ, sub_self, sub_self, sub_zero] at hnn
    rcases hc with rfl | rfl <;> nlinarith
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- The autocorrelation function `ρ(h) = γ(h)/γ(0)`. -/
noncomputable def acf (γ : ℤ → ℝ) (h : ℤ) : ℝ := γ h / γ 0

/-- **`|ρ(h)| ≤ 1`.** -/
theorem acf_abs_le_one {x : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hγ : Autocov μ x γ)
    (hxx : ∀ t s, Integrable (fun ω => x t ω * x s ω) μ) (h : ℤ) : |acf γ h| ≤ 1 := by
  unfold acf
  have hle := autocov_abs_le hγ hxx h
  rcases (abs_nonneg (γ h)).trans hle |>.eq_or_lt with h0 | h0
  · rw [← h0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hle

theorem acf_zero {γ : ℤ → ℝ} (h0 : γ 0 ≠ 0) : acf γ 0 = 1 := div_self h0

theorem acf_neg {x : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hγ : Autocov μ x γ) (h : ℤ) :
    acf γ (-h) = acf γ h := by
  unfold acf; rw [autocov_neg hγ]

/-- `σ² ψ₀² ≤ γ(0)` for a linear process. -/
theorem linAutocov_zero_ge {σ2 : ℝ} (hσ : 0 ≤ σ2) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) : σ2 * ψ 0 ^ 2 ≤ linAutocov σ2 ψ 0 := by
  unfold linAutocov
  have hB : ∀ j, |ψ j| ≤ ∑' j, |ψ j| := fun j => by
    simpa using hψ.sum_le_tsum {j} fun _ _ => abs_nonneg _
  have hs : Summable fun j => ψ j * ψ (j + (0 : ℤ).natAbs) := by
    refine Summable.of_norm_bounded (hψ.mul_right (∑' j, |ψ j|)) fun j => ?_
    simp only [Int.natAbs_zero, add_zero, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hσ
  have := hs.sum_le_tsum {0} fun j _ => by
    simp only [Int.natAbs_zero, add_zero]; exact mul_self_nonneg _
  simpa [sq] using this

/-- **AR(1) autocorrelations** `ρ(h) = a^{|h|}`. -/
theorem ar1_acf {σ2 : ℝ} (hσ : σ2 ≠ 0) {a : ℝ} (ha : |a| < 1) (h : ℤ) :
    acf (linAutocov σ2 fun j => a ^ j) h = a ^ h.natAbs := by
  have h1 : 1 - a ^ 2 ≠ 0 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    linarith
  unfold acf
  rw [ar1_linAutocov σ2 ha, ar1_linAutocov σ2 ha]
  simp only [Int.natAbs_zero, pow_zero]
  field_simp

/-- **ARMA(1, 1) autocorrelations** `ρ(n+1) = aⁿ (a + b)(1 + ab)/(1 + 2ab + b²)`. -/
theorem arma11_acf_succ {σ2 : ℝ} (hσ : σ2 ≠ 0) {a : ℝ} (ha : |a| < 1) (b : ℝ) (n : ℕ) :
    acf (linAutocov σ2 fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ((n + 1 : ℕ) : ℤ)
      = a ^ n * ((a + b) * (1 + a * b)) / (1 + 2 * a * b + b ^ 2) := by
  have ha2 : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
  have h1 : 1 - a ^ 2 ≠ 0 := by linarith
  have h2 : 1 + 2 * a * b + b ^ 2 ≠ 0 := by nlinarith [sq_nonneg (a + b)]
  unfold acf
  rw [arma11_linAutocov_succ σ2 ha b n, arma11_linAutocov_zero σ2 ha b]
  field_simp

/-- **Autocorrelation recursion for the causal AR(p+1)**: `ρ(h) = Σⱼ φⱼ ρ(h − 1 − j)`, `h ≥ 1`. -/
theorem ar_causal_acf_rec [IsFiniteMeasure μ] {p : ℕ} {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K)
    {h : ℤ} (hh : 1 ≤ h) :
    acf (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) h
      = ∑ j : Fin (p + 1), φ j * acf (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) (h - 1 - j) := by
  obtain ⟨-, -, -, hyw, -, -⟩ := ar_causal_yule_walker hroots hε hK
  unfold acf
  rw [hyw h hh, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _

/-- The AR(2) coefficients `φ = (5/6, −1/6)`. -/
noncomputable def ar2φ : Fin 2 → ℝ := ![5 / 6, -1 / 6]

/-- Its lag polynomial `1 − (5/6) z + (1/6) z² = (1 − z/2)(1 − z/3)` satisfies the root
condition: every root is `2` or `3`, so lies outside the unit circle. -/
theorem ar2_lagPoly_roots :
    ∀ z : ℂ, ARMA.lagPoly (p := 1) (fun j => (ar2φ j : ℂ)) z = 0 → 1 < ‖z‖ := by
  intro z hz
  simp [ARMA.lagPoly, Fin.sum_univ_succ, ar2φ] at hz
  have : (z - 2) * (z - 3) = 0 := by linear_combination 6 * hz
  rcases mul_eq_zero.mp this with h | h
  · rw [sub_eq_zero.mp h]; norm_num
  · rw [sub_eq_zero.mp h]; norm_num

/-- **Non-vacuity: a causal AR(2).** With Rademacher noise, the causal solution of
`x_t = (5/6) x_{t−1} − (1/6) x_{t−2} + ε_t` solves the recursion, has mean zero and
autocovariance `γ = linAutocov 1 ψ` with `γ(0) ≥ 1`, and its
Yule–Walker equations give `ρ(1) = 5/7`, `ρ(2) = 3/7`. -/
theorem ar2_acf_witness :
    IsAR ar2φ (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (fun t => WhiteNoise.rad t) ∧
    (∀ t, ∫ ω, linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t) t ω
      ∂(WhiteNoise.coins ℤ) = 0) ∧
    Autocov (WhiteNoise.coins ℤ) (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) ∧
    1 ≤ linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0) 0 ∧
    acf (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) 1 = 5 / 7 ∧
    acf (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) 2 = 3 / 7 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  obtain ⟨hAR, hγ, -, hyw, -, -⟩ := ar_causal_yule_walker ar2_lagPoly_roots hwn hK
  set γ := linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)
  have hψ := ARMA.summable_psiW_ar_of_roots ar2_lagPoly_roots
  have h0 : 1 ≤ γ 0 := by
    have := linAutocov_zero_ge zero_le_one hψ
    rwa [psiW_delta0_zero, one_pow, mul_one] at this
  have hneg : γ (-1) = γ 1 := by simp [γ, linAutocov]
  have e1 := hyw 1 le_rfl
  have e2 := hyw 2 (by norm_num)
  simp [Fin.sum_univ_succ, ar2φ] at e1 e2
  norm_num at e1 e2
  rw [hneg] at e1
  have hg1 : γ 1 = 5 / 7 * γ 0 := by linarith
  have hg2 : γ 2 = 3 / 7 * γ 0 := by rw [e2, hg1]; ring
  have hne : γ 0 ≠ 0 := by linarith
  refine ⟨hAR, linProc_mean hwn hK hψ, hγ, h0, ?_, ?_⟩
  · unfold acf; rw [hg1]; field_simp
  · unfold acf; rw [hg2]; field_simp

end Econ.TimeSeries.MA
