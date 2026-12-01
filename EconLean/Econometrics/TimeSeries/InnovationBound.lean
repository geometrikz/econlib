/-
# Innovation variance bounds: `σ² ≤ γ(0)` and `ρ(1)² < 1`

Hamilton, *Time Series Analysis* (1994), §3.4 and §4.2 (the innovation is the one-step forecast
error, whose variance cannot exceed that of the series); Brockwell and Davis (1991), §5.1.

If `ε` satisfies `Innovation` (uncorrelated with the past of `x`, `E[ε_t x_t] = σ²`; only
`t = 1` is used) and separately `E[ε_1²] = σ²` (hypothesis `hεε`), then for all `a, b`

  `0 ≤ E[(a x_1 − b x_0 − a ε_1)²] = (a² + b²) γ(0) − 2ab γ(1) − a² σ²`   (`innovation_quadratic`).

* `innovation_var_le` : `σ² ≤ γ(0)` (take `a = 1`, `b = 0`).
* `innovation_acf1_sq_lt` : **if `σ² > 0`, then `ρ(1)² < 1`** (take `a = γ(0)`, `b = γ(1)`:
  `γ(0)(γ(0)² − γ(1)² − γ(0)σ²) ≥ 0`).
* `ar_causal_acf1_sq_lt` : the causal AR(p+1) with bounded white noise, `σ² > 0`, has `ρ(1)² < 1`.
* `ar2_causal_pacf2'` : hence `α₂ = φ₂` for the causal AR(2) **without** assuming `ρ(1)² ≠ 1`.
-/
module

public import EconLean.Econometrics.TimeSeries.PACF

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The innovation quadratic**: `0 ≤ (a² + b²) γ(0) − 2ab γ(1) − a² σ²`. -/
theorem innovation_quadratic {x ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {σ2 : ℝ} (hγ : Autocov μ x γ)
    (hinn : Innovation μ x ε σ2) (hεε : ∫ ω, ε 1 ω * ε 1 ω ∂μ = σ2)
    (hxx : ∀ t s, Integrable (fun ω => x t ω * x s ω) μ)
    (hεx : ∀ t s, Integrable (fun ω => ε t ω * x s ω) μ)
    (hεi : Integrable (fun ω => ε 1 ω * ε 1 ω) μ) (a b : ℝ) :
    0 ≤ (a ^ 2 + b ^ 2) * γ 0 - 2 * a * b * γ 1 - a ^ 2 * σ2 := by
  have hnn : 0 ≤ ∫ ω, (a * x 1 ω - b * x 0 ω - a * ε 1 ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (a * x 1 ω - b * x 0 ω - a * ε 1 ω) ^ 2) = fun ω =>
      a ^ 2 * (x 1 ω * x 1 ω) + b ^ 2 * (x 0 ω * x 0 ω) + a ^ 2 * (ε 1 ω * ε 1 ω)
        - (2 * a * b) * (x 1 ω * x 0 ω) - (2 * a ^ 2) * (ε 1 ω * x 1 ω)
        + (2 * a * b) * (ε 1 ω * x 0 ω) := by
    funext ω; ring
  have i1 : Integrable (fun ω => a ^ 2 * (x 1 ω * x 1 ω)) μ := (hxx 1 1).const_mul _
  have i2 : Integrable (fun ω => b ^ 2 * (x 0 ω * x 0 ω)) μ := (hxx 0 0).const_mul _
  have i3 : Integrable (fun ω => a ^ 2 * (ε 1 ω * ε 1 ω)) μ := hεi.const_mul _
  have i4 : Integrable (fun ω => (2 * a * b) * (x 1 ω * x 0 ω)) μ := (hxx 1 0).const_mul _
  have i5 : Integrable (fun ω => (2 * a ^ 2) * (ε 1 ω * x 1 ω)) μ := (hεx 1 1).const_mul _
  have i6 : Integrable (fun ω => (2 * a * b) * (ε 1 ω * x 0 ω)) μ := (hεx 1 0).const_mul _
  have i12 : Integrable (fun ω => a ^ 2 * (x 1 ω * x 1 ω) + b ^ 2 * (x 0 ω * x 0 ω)) μ :=
    i1.add i2
  have i123 : Integrable (fun ω => a ^ 2 * (x 1 ω * x 1 ω) + b ^ 2 * (x 0 ω * x 0 ω)
      + a ^ 2 * (ε 1 ω * ε 1 ω)) μ := i12.add i3
  have i1234 : Integrable (fun ω => a ^ 2 * (x 1 ω * x 1 ω) + b ^ 2 * (x 0 ω * x 0 ω)
      + a ^ 2 * (ε 1 ω * ε 1 ω) - (2 * a * b) * (x 1 ω * x 0 ω)) μ := i123.sub i4
  have i12345 : Integrable (fun ω => a ^ 2 * (x 1 ω * x 1 ω) + b ^ 2 * (x 0 ω * x 0 ω)
      + a ^ 2 * (ε 1 ω * ε 1 ω) - (2 * a * b) * (x 1 ω * x 0 ω)
      - (2 * a ^ 2) * (ε 1 ω * x 1 ω)) μ := i1234.sub i5
  rw [hexp, integral_add i12345 i6, integral_sub i1234 i5, integral_sub i123 i4,
    integral_add i12 i3, integral_add i1 i2] at hnn
  simp only [integral_const_mul] at hnn
  rw [hγ, hγ, hγ, hεε, hinn.2 1, hinn.1 1 0 (by norm_num)] at hnn
  norm_num at hnn
  linarith

/-- **`σ² ≤ γ(0)`.** -/
theorem innovation_var_le {x ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {σ2 : ℝ} (hγ : Autocov μ x γ)
    (hinn : Innovation μ x ε σ2) (hεε : ∫ ω, ε 1 ω * ε 1 ω ∂μ = σ2)
    (hxx : ∀ t s, Integrable (fun ω => x t ω * x s ω) μ)
    (hεx : ∀ t s, Integrable (fun ω => ε t ω * x s ω) μ)
    (hεi : Integrable (fun ω => ε 1 ω * ε 1 ω) μ) : σ2 ≤ γ 0 := by
  have := innovation_quadratic hγ hinn hεε hxx hεx hεi 1 0
  linarith

/-- **`ρ(1)² < 1`** when the innovation variance is positive. -/
theorem innovation_acf1_sq_lt {x ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {σ2 : ℝ} (hγ : Autocov μ x γ)
    (hinn : Innovation μ x ε σ2) (hεε : ∫ ω, ε 1 ω * ε 1 ω ∂μ = σ2)
    (hxx : ∀ t s, Integrable (fun ω => x t ω * x s ω) μ)
    (hεx : ∀ t s, Integrable (fun ω => ε t ω * x s ω) μ)
    (hεi : Integrable (fun ω => ε 1 ω * ε 1 ω) μ) (hσ : 0 < σ2) : acf γ 1 ^ 2 < 1 := by
  have h0 : 0 < γ 0 := lt_of_lt_of_le hσ (innovation_var_le hγ hinn hεε hxx hεx hεi)
  have hq := innovation_quadratic hγ hinn hεε hxx hεx hεi (γ 0) (γ 1)
  have key : γ 1 ^ 2 < γ 0 ^ 2 := by
    have : 0 ≤ γ 0 * (γ 0 ^ 2 - γ 1 ^ 2 - γ 0 * σ2) := by nlinarith
    have h2 : 0 ≤ γ 0 ^ 2 - γ 1 ^ 2 - γ 0 * σ2 := (mul_nonneg_iff_of_pos_left h0).mp this
    nlinarith [mul_pos h0 hσ]
  unfold acf
  rw [div_pow, div_lt_one (by positivity)]
  exact key

/-- **Causal AR(p+1)**: `ρ(1)² < 1` when `σ² > 0`. -/
theorem ar_causal_acf1_sq_lt [IsFiniteMeasure μ] {p : ℕ} {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (hσ : 0 < σ2) {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) :
    acf (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) 1 ^ 2 < 1 := by
  obtain ⟨-, hγ, hinn, -, -, -⟩ := ar_causal_yule_walker hroots hε hK
  have hψ := ARMA.summable_psiW_ar_of_roots hroots
  have hL2 := memLp_linProc hε hK hψ
  have hεε : ∫ ω, ε 1 ω * ε 1 ω ∂μ = σ2 := by rw [hε.2.2]; simp
  exact innovation_acf1_sq_lt hγ hinn hεε (fun t s => (hL2 t).integrable_mul (hL2 s))
    (fun t s => (hε.1 t).integrable_mul (hL2 s)) (integrable_noise_mul hε 1 1) hσ

/-- **Causal AR(2)**: `α₂ = φ₂`, with no extra hypothesis. -/
theorem ar2_causal_pacf2' [IsFiniteMeasure μ] {φ : Fin 2 → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (p := 1) (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (hσ : 0 < σ2) {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) :
    pacf2 (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) = φ 1 :=
  ar2_causal_pacf2 hroots hε hσ hK (ar_causal_acf1_sq_lt hroots hε hσ hK).ne

end Econ.TimeSeries.MA
