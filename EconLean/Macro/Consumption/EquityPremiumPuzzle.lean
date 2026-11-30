/-
# The equity premium and risk-free rate puzzles (log-normal CCAPM)

Mehra and Prescott (1985), "The Equity Premium: A Puzzle", JME; Weil
(1989), "The Equity Premium Puzzle and the Risk-Free Rate Puzzle", JME;
Hansen and Singleton (1983), JPE; Campbell, *Financial Decisions and
Markets*, ch. 6.

**Setting.** Log consumption growth is `g + σ z` with `z ~ N(0, 1)`,
`σ ≥ 0`. With CRRA utility (risk aversion `γ > 0`, discount factor
`β > 0`) the stochastic discount factor is `m(z) = β exp(−γ (g + σ z))`.
The risk-free rate is `R_f = 1/E m`. A risky asset has log return
`a + b z`, perfectly correlated with consumption growth (`|b|` is its
return volatility); it is **priced** when `E[m R] = 1` (the consumption
Euler equation).

**Results.**
* `mean_sdf`, `log_rf`: `log R_f = −log β + γ g − γ² σ²/2`.
* `priced_iff`: the asset is priced iff `a = γ g − log β − (b − γσ)²/2`.
* `premium`: for a priced asset, the (log of the expected gross) equity
  premium is `log E R − log R_f = γ σ b`. (With imperfect correlation the
  premium would be `γ σ_c σ_r ρ`; that case, which needs a second shock,
  is not formalized here, so perfect correlation is the model's best case
  only as commentary.)
* `equity_premium_puzzle`: with Mehra–Prescott-style moments
  (`σ = 0.036`, `b = 0.167`) a premium of at least `6%` requires
  `γ ≥ 0.06/(0.036 · 0.167) ≈ 9.98`.
* `riskfree_rate_puzzle` (Weil's form): with mean log growth
  `g ≥ 0.0172` (Mehra–Prescott's 1.8% arithmetic growth, converted),
  `σ = 0.036` and `γ ∈ [10, 20]`, matching an observed log risk-free rate
  of at most 1% requires `β > 1.07` (a clearly negative rate of time
  preference); `riskfree_rate_high`: with `β ≤ 1` the log risk-free rate
  is then at least 8%. The map `γ ↦ γ g − γ²σ²/2` is hump-shaped (it peaks
  near `γ = g/σ² ≈ 13`): for much larger `γ` precautionary saving lowers
  the rate, so the `γ` window matters.

**Deviations.** One-period log-normal i.i.d. growth; the risky asset is
perfectly correlated with consumption (the best case for the model, as
commentary; see `premium`); the
moments are representative US annual values, not estimated here. The
data's `1.8%` is mean arithmetic growth and `6%` an arithmetic mean
premium, while here `g` is mean log growth (so `g ≥ 0.0172` is assumed,
covering `log 1.018 − σ²/2`) and the premium is `log(E R/R_f)`. The shock
is `z ~ N(0, 1)` (`N01 = gaussianReal 0 1`).
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace EquityPremiumPuzzle

open MeasureTheory ProbabilityTheory Real

structure Params where
  β : ℝ
  γ : ℝ
  g : ℝ
  σ : ℝ
  hβ : 0 < β
  hγ : 0 < γ
  hσ : 0 ≤ σ

namespace Params
variable (P : Params)

abbrev N01 : Measure ℝ := gaussianReal 0 1

/-- The stochastic discount factor. -/
def sdf (z : ℝ) : ℝ := P.β * exp (-(P.γ * (P.g + P.σ * z)))

/-- The risk-free gross return. -/
def Rf : ℝ := (∫ z, P.sdf z ∂N01)⁻¹

/-- The asset with log return `a + b z` is priced by the SDF. -/
def Priced (a b : ℝ) : Prop := ∫ z, P.sdf z * exp (a + b * z) ∂N01 = 1

theorem integral_exp_mul (s : ℝ) : ∫ z, exp (s * z) ∂N01 = exp (s ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
  simpa [mgf] using this

theorem integral_const_mul_exp (C c s : ℝ) :
    ∫ z, C * exp (c + s * z) ∂N01 = C * exp (c + s ^ 2 / 2) := by
  have e : (fun z => C * exp (c + s * z)) = fun z => (C * exp c) * exp (s * z) := by
    funext z; rw [exp_add]; ring
  rw [e, integral_const_mul, integral_exp_mul, mul_assoc, ← exp_add]

theorem mean_sdf : ∫ z, P.sdf z ∂N01 = P.β * exp (-(P.γ * P.g) + P.γ ^ 2 * P.σ ^ 2 / 2) := by
  have e : (fun z => P.sdf z) = fun z => P.β * exp (-(P.γ * P.g) + (-(P.γ * P.σ)) * z) := by
    funext z; unfold sdf; ring_nf
  rw [e, integral_const_mul_exp]; ring_nf

/-- **The risk-free rate.** -/
theorem log_rf : log P.Rf = -log P.β + P.γ * P.g - P.γ ^ 2 * P.σ ^ 2 / 2 := by
  unfold Rf; rw [P.mean_sdf, log_inv, log_mul P.hβ.ne' (exp_pos _).ne', log_exp]; ring

theorem euler_integral (a b : ℝ) : ∫ z, P.sdf z * exp (a + b * z) ∂N01 =
    P.β * exp (-(P.γ * P.g) + a + (b - P.γ * P.σ) ^ 2 / 2) := by
  have e : (fun z => P.sdf z * exp (a + b * z)) =
      fun z => P.β * exp ((-(P.γ * P.g) + a) + (b - P.γ * P.σ) * z) := by
    funext z; unfold sdf; rw [mul_assoc, ← exp_add]; ring_nf
  rw [e, integral_const_mul_exp]

/-- **Pricing condition.** -/
theorem priced_iff (a b : ℝ) :
    P.Priced a b ↔ a = P.γ * P.g - log P.β - (b - P.γ * P.σ) ^ 2 / 2 := by
  unfold Priced; rw [P.euler_integral]
  constructor
  · intro h
    have := congrArg log h
    rw [log_mul P.hβ.ne' (exp_pos _).ne', log_exp, log_one] at this
    linarith
  · intro h
    rw [h, ← exp_log P.hβ, ← exp_add]; ring_nf; simp

theorem log_mean_return (a b : ℝ) : log (∫ z, exp (a + b * z) ∂N01) = a + b ^ 2 / 2 := by
  have := integral_const_mul_exp 1 a b
  simp only [one_mul] at this
  rw [this, log_exp]

/-- **The CCAPM equity premium** `log E R − log R_f = γ σ b`. -/
theorem premium {a b : ℝ} (h : P.Priced a b) :
    log (∫ z, exp (a + b * z) ∂N01) - log P.Rf = P.γ * P.σ * b := by
  rw [log_mean_return, P.log_rf, (P.priced_iff a b).1 h]; ring

/-- **The equity premium puzzle**: matching a 6% premium with
`σ = 0.036` and return volatility `0.167` needs `γ > 9.9`. -/
theorem equity_premium_puzzle {a : ℝ} (hσ : P.σ = 0.036) (h : P.Priced a 0.167)
    (hprem : 0.06 ≤ log (∫ z, exp (a + 0.167 * z) ∂N01) - log P.Rf) :
    0.06 / (0.036 * 0.167) ≤ P.γ := by
  rw [P.premium h, hσ] at hprem
  rw [div_le_iff₀ (by norm_num)]; linarith

theorem growth_term (hg : 0.0172 ≤ P.g) (hσ : P.σ = 0.036) (hγ1 : 10 ≤ P.γ)
    (hγ2 : P.γ ≤ 20) : 0.0848 ≤ P.γ * P.g - P.γ ^ 2 * P.σ ^ 2 / 2 := by
  rw [hσ]
  have h1 : 0.0172 * P.γ ≤ P.γ * P.g := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 hγ2)]

/-- **The risk-free rate puzzle** (Weil): with `γ ∈ [10, 20]`, matching a
log risk-free rate of at most 1% requires `β > 1.07`. -/
theorem riskfree_rate_puzzle (hg : 0.0172 ≤ P.g) (hσ : P.σ = 0.036)
    (hγ1 : 10 ≤ P.γ) (hγ2 : P.γ ≤ 20) (hrf : log P.Rf ≤ 0.01) : 1.07 < P.β := by
  have ht := P.growth_term hg hσ hγ1 hγ2
  rw [P.log_rf] at hrf
  have hl : 0.0748 ≤ log P.β := by linarith
  have := add_one_le_exp (log P.β)
  rw [exp_log P.hβ] at this
  linarith

/-- With `β ≤ 1` and such risk aversion the log risk-free rate is at
least 8%. -/
theorem riskfree_rate_high (hβ1 : P.β ≤ 1) (hg : 0.0172 ≤ P.g) (hσ : P.σ = 0.036)
    (hγ1 : 10 ≤ P.γ) (hγ2 : P.γ ≤ 20) : 0.08 ≤ log P.Rf := by
  have ht := P.growth_term hg hσ hγ1 hγ2
  rw [P.log_rf]
  have : log P.β ≤ 0 := log_nonpos P.hβ.le hβ1
  linarith

end Params
end EquityPremiumPuzzle
end Econ

end
