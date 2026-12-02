/-
# The lag-3 partial autocorrelation (Durbin–Levinson)

Hamilton, *Time Series Analysis* (1994), §4.8 (the partial autocorrelation `α_m^{(m)}`, the last
coefficient of the population regression of `x_t` on `x_{t−1}, …, x_{t−m}`); Brockwell and Davis
(1991), §3.4 and §5.2 (the Durbin–Levinson algorithm, Proposition 5.2.1).

With `ρ = acf γ`, `α₂ = pacf2 γ` and the order-2 coefficient `φ₂₁ = ρ(1)(1 − α₂)` (`dl21`), the
Durbin–Levinson step gives

  `α₃ = (ρ(3) − φ₂₁ ρ(2) − α₂ ρ(1)) / (1 − φ₂₁ ρ(1) − α₂ ρ(2))`   (`pacf3`).

* `pacf3_of_solution` : **`pacf3` is the PACF**: if `(a₁, a₂, a₃)` solves the order-3
  Yule–Walker system `ρ(k) = Σⱼ aⱼ ρ(k − j)` (`k = 1, 2, 3`, with `ρ(0) = 1` and `ρ` even), and
  `ρ(1)² ≠ 1` and the Durbin–Levinson denominator is nonzero, then `a₃ = pacf3 γ`.
* `pacf3_of_yw` : if `ρ` satisfies the AR(2) Yule–Walker recursion at lags 1–3 and
  `ρ(1)² ≠ 1`, then `α₃ = 0`.
* `ar2_causal_pacf3` : **for the causal AR(2) with bounded white noise of variance `σ² > 0`,
  `α₃ = 0`** (the PACF cuts off after lag `p = 2`).
* `ar1_pacf3` : for the AR(1) autocovariances, `α₃ = 0`.
* `ma1_pacf3`, `ma1_pacf3_ne_zero` : for the MA(1) `x_t = ε_t + b ε_{t−1}` (`σ² = 1`),
  `α₃ = b³/((1 + b²)(1 + b⁴)) = b³(1 − b²)/(1 − b⁸)` (Brockwell–Davis Example 3.4.2), nonzero for
  `b ≠ 0`: the PACF of an MA does not cut off.
* `ar2_pacf3_witness`, `ma1_pacf3_witness` : the causal AR(2) with `φ = (5/6, −1/6)` and the
  MA(1) with `b = 1`, both with Rademacher noise, have `α₃ = 0` and `α₃ = 1/4`.

**Scope.** Only lag 3; the general order-m PACF is not defined here. `pacf3` is a formula in `γ`;
it is the PACF only under the hypotheses of `pacf3_of_solution` (nonsingular 2 × 2 and 3 × 3
autocorrelation matrices). When `γ(0) = 0` or a denominator vanishes it returns a meaningless
value (division by zero is `0`).
-/
module

public import EconLean.Econometrics.TimeSeries.PACF
public import EconLean.Econometrics.TimeSeries.InnovationBound

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The order-2 Durbin–Levinson coefficient `φ₂₁ = ρ(1)(1 − α₂)`. -/
noncomputable def dl21 (γ : ℤ → ℝ) : ℝ := acf γ 1 * (1 - pacf2 γ)

/-- The lag-3 partial autocorrelation (Durbin–Levinson). -/
noncomputable def pacf3 (γ : ℤ → ℝ) : ℝ :=
  (acf γ 3 - dl21 γ * acf γ 2 - pacf2 γ * acf γ 1) / (1 - dl21 γ * acf γ 1 - pacf2 γ * acf γ 2)

/-- **`pacf3` is the last coefficient of the order-3 Yule–Walker solution.** -/
theorem pacf3_of_solution {γ : ℤ → ℝ} {a₁ a₂ a₃ : ℝ}
    (e1 : acf γ 1 = a₁ + a₂ * acf γ 1 + a₃ * acf γ 2)
    (e2 : acf γ 2 = a₁ * acf γ 1 + a₂ + a₃ * acf γ 1)
    (e3 : acf γ 3 = a₁ * acf γ 2 + a₂ * acf γ 1 + a₃)
    (hne : acf γ 1 ^ 2 ≠ 1) (hD : 1 - dl21 γ * acf γ 1 - pacf2 γ * acf γ 2 ≠ 0) :
    a₃ = pacf3 γ := by
  set r1 := acf γ 1
  set r2 := acf γ 2
  set r3 := acf γ 3
  set c2 := pacf2 γ with hc2def
  set c1 := dl21 γ with hc1def
  have hd : 1 - r1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hc2 : c2 * (1 - r1 ^ 2) = r2 - r1 ^ 2 := by
    simp only [hc2def, pacf2]; exact div_mul_cancel₀ _ hd
  have hc1 : c1 = r1 * (1 - c2) := rfl
  have ha2 : a₂ = c2 - a₃ * c1 := by
    have : (a₂ - (c2 - a₃ * c1)) * (1 - r1 ^ 2) = 0 := by
      rw [hc1]; linear_combination -e2 + r1 * e1 - (1 + a₃ * r1) * hc2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hd
  have ha1 : a₁ = c1 - a₃ * c2 := by
    have hr : c1 * r1 - r2 = -c2 := by
      rw [hc1]; linear_combination hc2
    linear_combination -e1 - r1 * ha2 + a₃ * hr - hc1
  unfold pacf3
  rw [eq_div_iff hD]
  linear_combination -e3 - r2 * ha1 - r1 * ha2

/-- **AR(2) Yule–Walker ⟹ `α₃ = 0`.** -/
theorem pacf3_of_yw {γ : ℤ → ℝ} {φ₁ φ₂ : ℝ} (h1 : acf γ 1 = φ₁ + φ₂ * acf γ 1)
    (h2 : acf γ 2 = φ₁ * acf γ 1 + φ₂) (h3 : acf γ 3 = φ₁ * acf γ 2 + φ₂ * acf γ 1)
    (hne : acf γ 1 ^ 2 ≠ 1) : pacf3 γ = 0 := by
  have hp2 : pacf2 γ = φ₂ := pacf2_of_yw h1 h2 hne
  have hd21 : dl21 γ = φ₁ := by
    unfold dl21; rw [hp2]; linear_combination h1
  unfold pacf3
  rw [hp2, hd21, h3]
  simp

/-- **Causal AR(2)**: `α₃ = 0`. -/
theorem ar2_causal_pacf3 [IsFiniteMeasure μ] {φ : Fin 2 → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (p := 1) (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (hσ : 0 < σ2) {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) :
    pacf3 (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) = 0 := by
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
  have e3 := ar_causal_acf_rec hroots hε hK (h := 3) (by norm_num)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at e1 e2 e3
  norm_num at e1 e2 e3
  rw [rn, r0] at e1
  rw [r0] at e2
  exact pacf3_of_yw (φ₁ := φ 0) (φ₂ := φ 1) (by linarith [e1]) (by linarith [e2])
    (by linarith [e3]) (ar_causal_acf1_sq_lt hroots hε hσ hK).ne

/-- **AR(1)**: `α₃ = 0`. -/
theorem ar1_pacf3 {σ2 : ℝ} (hσ : σ2 ≠ 0) {a : ℝ} (ha : |a| < 1) :
    pacf3 (linAutocov σ2 fun j => a ^ j) = 0 := by
  have r : ∀ h : ℤ, acf (linAutocov σ2 fun j => a ^ j) h = a ^ h.natAbs := ar1_acf hσ ha
  have hne : a ^ 2 ≠ 1 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    exact this.ne
  refine pacf3_of_yw (φ₁ := a) (φ₂ := 0) ?_ ?_ ?_ ?_ <;> simp only [r] <;> norm_num
  · ring
  · ring
  · simpa using hne

/-- **MA(1)**: `α₃ = b³/((1 + b²)(1 + b⁴))`. -/
theorem ma1_pacf3 (b : ℝ) :
    pacf3 (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1)
      = b ^ 3 / ((1 + b ^ 2) * (1 + b ^ 4)) := by
  have hp2 := ma1_pacf2 b
  obtain ⟨-, -, g0, g1, -, g2⟩ := ma1_witness b
  set γ := maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1
  have h1 : (1 + b ^ 2) ≠ 0 := by positivity
  have h2 : (1 + b ^ 2 + b ^ 4) ≠ 0 := by positivity
  have h4 : (1 + b ^ 4) ≠ 0 := by positivity
  have r1 : acf γ 1 = b / (1 + b ^ 2) := by unfold acf; rw [g0, g1]
  have r2 : acf γ 2 = 0 := by unfold acf; rw [g2 2 (by norm_num)]; simp
  have r3 : acf γ 3 = 0 := by unfold acf; rw [g2 3 (by norm_num)]; simp
  have hD : 1 - dl21 γ * acf γ 1 - pacf2 γ * acf γ 2 = (1 + b ^ 4) / (1 + b ^ 2 + b ^ 4) := by
    unfold dl21; rw [hp2, r1, r2]; field_simp; ring
  unfold pacf3
  rw [hD]
  unfold dl21
  rw [hp2, r1, r2, r3]
  field_simp
  ring

/-- The MA(1) lag-3 PACF is nonzero for `b ≠ 0`. -/
theorem ma1_pacf3_ne_zero {b : ℝ} (hb : b ≠ 0) :
    pacf3 (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1) ≠ 0 := by
  rw [ma1_pacf3]
  exact div_ne_zero (pow_ne_zero 3 hb) (by positivity)

/-- **Non-vacuity: a causal AR(2).** For `φ = (5/6, −1/6)` with Rademacher noise, the process
solves the AR(2) recursion, has autocovariance `γ`, and its PACF is `α₂ = −1/6`, `α₃ = 0`. -/
theorem ar2_pacf3_witness :
    IsAR ar2φ (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (fun t => WhiteNoise.rad t) ∧
    Autocov (WhiteNoise.coins ℤ) (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) ∧
    pacf2 (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) = -1 / 6 ∧
    pacf3 (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) = 0 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  obtain ⟨hAR, -, hAC, -, -, -⟩ := ar2_acf_witness
  exact ⟨hAR, hAC, ar2_pacf2_witness, ar2_causal_pacf3 ar2_lagPoly_roots hwn one_pos hK⟩

/-- **Non-vacuity: MA(1) with `b = 1`.** With Rademacher noise, `x_t = ε_t + ε_{t−1}` has
autocovariance `γ` and `α₃ = 1/4 ≠ 0`. -/
theorem ma1_pacf3_witness :
    Autocov (WhiteNoise.coins ℤ)
      (maProc (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0) 1
        (fun t => WhiteNoise.rad t))
      (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0) 1) ∧
    pacf3 (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then (1 : ℝ) else 0) 1)
      = 1 / 4 := by
  refine ⟨(ma1_witness 1).2.1, ?_⟩
  rw [ma1_pacf3]; norm_num

end Econ.TimeSeries.MA
