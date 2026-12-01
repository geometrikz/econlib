/-
# The lag-2 partial autocorrelation

Hamilton, *Time Series Analysis* (1994), §4.8 (the partial autocorrelation `α_m^{(m)}`, the last
coefficient of the population regression of `x_t` on `x_{t−1}, …, x_{t−m}`); Brockwell and Davis
(1991), §3.4. For `m = 2` the 2 × 2 Yule–Walker system gives (Cramer's rule)

  `α₂ = (ρ(2) − ρ(1)²) / (1 − ρ(1)²)`   (`pacf2`).

* `pacf2_of_yw` : if `ρ(1) = φ₁ + φ₂ ρ(1)` and `ρ(2) = φ₁ ρ(1) + φ₂` (the AR(2) Yule–Walker
  equations) and `ρ(1)² ≠ 1`, then `α₂ = φ₂`.
* `ar2_causal_pacf2` : **for the causal AR(2) with bounded white noise of variance `σ² > 0`,
  `α₂ = φ₂`** (given `ρ(1)² ≠ 1`; this always holds for such a process, since
  `γ(0)(1 − ρ(1)²) ≥ σ² > 0`, but it is assumed here rather than derived).
* `ar1_pacf2` : for the AR(1) autocovariances, `α₂ = 0` (only lag 2 is treated here).
* `ma1_pacf2`, `ma1_pacf2_ne_zero` : for the MA(1) `x_t = ε_t + b ε_{t−1}` (`σ² = 1`; the
  autocorrelations do not depend on `σ²`), `α₂ = −b²/(1 + b² + b⁴)`, nonzero for `b ≠ 0`.
* `ar2_pacf2_witness` : the causal AR(2) with `φ = (5/6, −1/6)` and Rademacher noise has
  `α₂ = −1/6 = φ₂`.

**Scope.** Only lag 2; the general PACF (last coefficient of the order-m Yule–Walker solution)
is not defined here.
-/
module

public import EconLean.Econometrics.TimeSeries.Autocorrelation

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The lag-2 partial autocorrelation `α₂ = (ρ(2) − ρ(1)²)/(1 − ρ(1)²)`. -/
noncomputable def pacf2 (γ : ℤ → ℝ) : ℝ := (acf γ 2 - acf γ 1 ^ 2) / (1 - acf γ 1 ^ 2)

/-- **The AR(2) Yule–Walker equations give `α₂ = φ₂`.** -/
theorem pacf2_of_yw {γ : ℤ → ℝ} {φ₁ φ₂ : ℝ} (h1 : acf γ 1 = φ₁ + φ₂ * acf γ 1)
    (h2 : acf γ 2 = φ₁ * acf γ 1 + φ₂) (hne : acf γ 1 ^ 2 ≠ 1) : pacf2 γ = φ₂ := by
  unfold pacf2
  have hd : 1 - acf γ 1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [div_eq_iff hd, h2]
  linear_combination -acf γ 1 * h1

/-- **Causal AR(2)**: `α₂ = φ₂`. -/
theorem ar2_causal_pacf2 [IsFiniteMeasure μ] {φ : Fin 2 → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (p := 1) (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (hσ : 0 < σ2) {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K)
    (hne : acf (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) 1 ^ 2 ≠ 1) :
    pacf2 (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) = φ 1 := by
  obtain ⟨-, hγ, -, -, -, -⟩ := ar_causal_yule_walker hroots hε hK
  set γ := linAutocov σ2 (ARMA.psiW φ ARMA.delta0)
  have hψ := ARMA.summable_psiW_ar_of_roots hroots
  have h0 : γ 0 ≠ 0 := by
    have := linAutocov_zero_ge hσ.le hψ
    rw [psiW_delta0_zero, one_pow, mul_one] at this
    linarith
  have r0 : acf γ 0 = 1 := acf_zero h0
  have rn : acf γ (-1) = acf γ 1 := acf_neg hγ 1
  have e1 := ar_causal_acf_rec hroots hε hK (h := 1) le_rfl
  have e2 := ar_causal_acf_rec hroots hε hK (h := 2) (by norm_num)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at e1 e2
  norm_num at e1 e2
  rw [rn, r0] at e1
  rw [r0] at e2
  exact pacf2_of_yw (φ₁ := φ 0) (by linarith [e1]) (by linarith [e2]) hne

/-- **AR(1)**: `α₂ = 0`. -/
theorem ar1_pacf2 {σ2 : ℝ} (hσ : σ2 ≠ 0) {a : ℝ} (ha : |a| < 1) :
    pacf2 (linAutocov σ2 fun j => a ^ j) = 0 := by
  unfold pacf2
  rw [ar1_acf hσ ha, ar1_acf hσ ha]
  norm_num

/-- **MA(1)**: `α₂ = −b²/(1 + b² + b⁴)`. -/
theorem ma1_pacf2 (b : ℝ) :
    pacf2 (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1)
      = -b ^ 2 / (1 + b ^ 2 + b ^ 4) := by
  obtain ⟨-, -, g0, g1, -, g2⟩ := ma1_witness b
  unfold pacf2 acf
  rw [g0, g1, g2 2 (by norm_num)]
  have h1 : (1 + b ^ 2) ≠ 0 := by positivity
  have h2 : (1 + b ^ 2 + b ^ 4) ≠ 0 := by positivity
  have h3 : 1 - (b / (1 + b ^ 2)) ^ 2 ≠ 0 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 h1)]
    exact div_ne_zero (by nlinarith [sq_nonneg b, sq_nonneg (b ^ 2)]) (pow_ne_zero 2 h1)
  rw [div_eq_div_iff h3 h2]
  field_simp
  ring

/-- The MA(1) lag-2 PACF is nonzero for `b ≠ 0`. -/
theorem ma1_pacf2_ne_zero {b : ℝ} (hb : b ≠ 0) :
    pacf2 (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1) ≠ 0 := by
  rw [ma1_pacf2]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hb)) (by positivity)

/-- **Non-vacuity: a causal AR(2).** For `φ = (5/6, −1/6)` with Rademacher noise, `α₂ = −1/6`,
computed from the explicit `ρ(1) = 5/7`, `ρ(2) = 3/7` (see `ar2_pacf2_witness_general` for the
general route). -/
theorem ar2_pacf2_witness :
    pacf2 (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) = -1 / 6 := by
  obtain ⟨-, -, -, -, r1, r2⟩ := ar2_acf_witness
  unfold pacf2
  rw [r1, r2]
  norm_num

/-- The general theorem applies to the witness (its hypotheses are satisfiable). -/
theorem ar2_pacf2_witness_general :
    pacf2 (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) = ar2φ 1 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  obtain ⟨-, -, -, -, r1, -⟩ := ar2_acf_witness
  exact ar2_causal_pacf2 ar2_lagPoly_roots hwn one_pos hK (by rw [r1]; norm_num)

end Econ.TimeSeries.MA
