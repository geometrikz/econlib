/-
# The welfare cost of business cycles

Lucas (1987), *Models of Business Cycles*, ch. III; Lucas (2003),
"Macroeconomic Priorities", AER; Ljungqvist and Sargent, *Recursive Macroeconomic Theory*
(asset-pricing chapter).

**Setting.** Consumption is log-normal around its trend `c̄ > 0`:
`c(z) = c̄ exp(−σ²/2 + σ z)` with `z ~ N(0, 1)`, so `E c = c̄` (`mean_cons`).
Utility is CRRA with relative risk aversion `γ > 0`:
`u(c) = c^{1−γ}/(1−γ)` for `γ ≠ 1` and `u(c) = log c` for `γ = 1`.
The **compensation** for fluctuations is the uniform proportional
increase `λ` in consumption that makes the household indifferent between
the risky stream and the certain trend: `E u((1 + λ) c) = u(c̄)`.

**Results.**
* `expected_utility`: closed form of `W(λ) = E u((1 + λ) c)` via the
  Gaussian moment generating function.
* `compensation_iff`: the unique compensation (`λ > −1`) is
  `λ* = exp(γ σ²/2) − 1`. The restriction `λ > −1` (positive scaled
  consumption) is essential: Lean's `log` and `rpow` take junk values on
  negative arguments.
* `lamstar_bounds`: `γσ²/2 ≤ λ* ≤ γσ²/2 · exp(γσ²/2)`, so `λ* ≈ γσ²/2`.
* `lucas_number`: with log utility and `σ = 0.032` (Lucas (2003)'s
  estimate of the standard deviation of log consumption about a linear
  trend, 1947–2001), the compensation lies in `[0.000512, 0.000513)`:
  eliminating all consumption variability is worth about one-twentieth of
  one percent of consumption. (Lucas (1987) used `σ ≈ 0.013`, giving an
  even smaller number.)

**Deviations.** A single period (equivalently i.i.d. deviations from a
deterministic trend each period with time-separable utility, so the
per-period compensation is the same for the whole stream); no
persistence, no heterogeneity or uninsured idiosyncratic risk. As in
Lucas, `λ` compensates relative to the mean path `c̄`, not the
certainty-equivalent path.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace LucasCost

open MeasureTheory ProbabilityTheory Real

structure Params where
  γ : ℝ
  σ : ℝ
  cbar : ℝ
  hγ : 0 < γ
  hc : 0 < cbar

namespace Params
variable (P : Params)

/-- CRRA utility. -/
def u (c : ℝ) : ℝ := if P.γ = 1 then log c else c ^ (1 - P.γ) / (1 - P.γ)

/-- Log-normal consumption. -/
def cons (z : ℝ) : ℝ := P.cbar * exp (-(P.σ ^ 2 / 2) + P.σ * z)

/-- The standard normal law. -/
abbrev N01 : Measure ℝ := gaussianReal 0 1

/-- Expected utility of the scaled stream. -/
def W (lam : ℝ) : ℝ := ∫ z, P.u ((1 + lam) * P.cons z) ∂N01

/-- The compensation. -/
def lamstar : ℝ := exp (P.γ * P.σ ^ 2 / 2) - 1

theorem integral_exp_mul (s : ℝ) : ∫ z, exp (s * z) ∂N01 = exp (s ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
  simpa [mgf] using this

/-- Consumption has mean `c̄`. -/
theorem mean_cons : ∫ z, P.cons z ∂N01 = P.cbar := by
  have e : (fun z => P.cons z) = fun z => P.cbar * exp (-(P.σ ^ 2 / 2)) * exp (P.σ * z) := by
    funext z; unfold cons; rw [exp_add]; ring
  rw [e, integral_const_mul, integral_exp_mul, mul_assoc, ← exp_add]; simp

/-- **Expected utility in closed form.** -/
theorem expected_utility {lam : ℝ} (hl : -1 < lam) :
    P.W lam = if P.γ = 1 then log ((1 + lam) * P.cbar) - P.σ ^ 2 / 2
      else ((1 + lam) * P.cbar) ^ (1 - P.γ) / (1 - P.γ) *
        exp (-(P.γ * (1 - P.γ) * P.σ ^ 2 / 2)) := by
  have hk : 0 < (1 + lam) * P.cbar := mul_pos (by linarith) P.hc
  unfold W u
  by_cases h1 : P.γ = 1
  · simp only [h1, ite_true]
    have e : (fun z => log ((1 + lam) * P.cons z)) =
        fun z => (log ((1 + lam) * P.cbar) - P.σ ^ 2 / 2) + P.σ * z := by
      funext z; unfold cons
      rw [← mul_assoc, log_mul hk.ne' (exp_pos _).ne', log_exp]; ring
    have hi : Integrable (fun z : ℝ => z) N01 :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    rw [e, integral_add (integrable_const _) (hi.const_mul _), integral_const,
      integral_const_mul, integral_id_gaussianReal]
    simp
  · simp only [h1, ite_false]
    have e : (fun z => ((1 + lam) * P.cons z) ^ (1 - P.γ) / (1 - P.γ)) =
        fun z => ((1 + lam) * P.cbar) ^ (1 - P.γ) / (1 - P.γ) *
          exp ((1 - P.γ) * (-(P.σ ^ 2 / 2))) * exp ((1 - P.γ) * P.σ * z) := by
      funext z; unfold cons
      rw [← mul_assoc, mul_rpow hk.le (exp_pos _).le, ← exp_mul]
      rw [show (-(P.σ ^ 2 / 2) + P.σ * z) * (1 - P.γ) =
        (1 - P.γ) * (-(P.σ ^ 2 / 2)) + (1 - P.γ) * P.σ * z by ring, exp_add]
      ring
    rw [e, integral_const_mul, integral_exp_mul, mul_assoc, ← exp_add]
    congr 2; ring

theorem u_cbar : P.u P.cbar = if P.γ = 1 then log P.cbar else P.cbar ^ (1 - P.γ) / (1 - P.γ) :=
  rfl

/-- **The compensation for consumption fluctuations** is unique and equals
`exp(γσ²/2) − 1`. -/
theorem compensation_iff {lam : ℝ} (hl : -1 < lam) :
    P.W lam = P.u P.cbar ↔ lam = P.lamstar := by
  have h1l : 0 < 1 + lam := by linarith
  rw [P.expected_utility hl, P.u_cbar]
  unfold lamstar
  by_cases h1 : P.γ = 1
  · simp only [h1, ite_true, one_mul]
    rw [log_mul h1l.ne' P.hc.ne']
    constructor
    · intro h
      have : log (1 + lam) = P.σ ^ 2 / 2 := by linarith
      rw [← this, exp_log h1l]; ring
    · intro h
      rw [h, show 1 + (exp (P.σ ^ 2 / 2) - 1) = exp (P.σ ^ 2 / 2) by ring, log_exp]; ring
  · simp only [h1, ite_false]
    have hne : 1 - P.γ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [mul_rpow h1l.le P.hc.le]
    have hcp : 0 < P.cbar ^ (1 - P.γ) := rpow_pos_of_pos P.hc _
    have key : (1 + lam) ^ (1 - P.γ) * P.cbar ^ (1 - P.γ) / (1 - P.γ) *
          exp (-(P.γ * (1 - P.γ) * P.σ ^ 2 / 2)) = P.cbar ^ (1 - P.γ) / (1 - P.γ) ↔
        (1 + lam) ^ (1 - P.γ) = exp (P.γ * P.σ ^ 2 / 2) ^ (1 - P.γ) := by
      rw [← exp_mul]
      have he : exp (-(P.γ * (1 - P.γ) * P.σ ^ 2 / 2)) * exp (P.γ * P.σ ^ 2 / 2 * (1 - P.γ)) = 1 := by
        rw [← exp_add]; ring_nf; simp
      have hA : P.cbar ^ (1 - P.γ) / (1 - P.γ) ≠ 0 := div_ne_zero hcp.ne' hne
      set X := (1 + lam) ^ (1 - P.γ)
      set E := exp (-(P.γ * (1 - P.γ) * P.σ ^ 2 / 2))
      set F := exp (P.γ * P.σ ^ 2 / 2 * (1 - P.γ))
      rw [show X * P.cbar ^ (1 - P.γ) / (1 - P.γ) * E =
        (X * E) * (P.cbar ^ (1 - P.γ) / (1 - P.γ)) by ring, mul_eq_right₀ hA]
      constructor
      · intro h
        calc X = X * (E * F) := by rw [he, mul_one]
          _ = (X * E) * F := by ring
          _ = F := by rw [h, one_mul]
      · intro h; rw [h, mul_comm]; exact he
    rw [key, rpow_left_inj h1l.le (exp_pos _).le hne]
    constructor <;> intro h <;> linarith

/-- **Size of the compensation**: `λ* ≈ γσ²/2`. -/
theorem lamstar_bounds :
    P.γ * P.σ ^ 2 / 2 ≤ P.lamstar ∧
      P.lamstar ≤ P.γ * P.σ ^ 2 / 2 * exp (P.γ * P.σ ^ 2 / 2) := by
  set x := P.γ * P.σ ^ 2 / 2
  unfold lamstar
  constructor
  · linarith [add_one_le_exp x]
  · have h := add_one_le_exp (-x)
    have hx : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]

/-- **Lucas's number**: with log utility and `σ = 0.032`, the compensation
that makes the household indifferent lies in `[0.000512, 0.000513)`. -/
theorem lucas_number (hγ : P.γ = 1) (hσ : P.σ = 0.032) {lam : ℝ} (hl : -1 < lam)
    (h : P.W lam = P.u P.cbar) : 0.000512 ≤ lam ∧ lam < 0.000513 := by
  rw [(P.compensation_iff hl).1 h]
  have hx : P.γ * P.σ ^ 2 / 2 = 0.000512 := by rw [hγ, hσ]; norm_num
  unfold lamstar; rw [hx]
  have h1 := add_one_le_exp (0.000512 : ℝ)
  have h2 := add_one_le_exp (-(0.000512 : ℝ))
  have he : exp (-(0.000512 : ℝ)) * exp 0.000512 = 1 := by rw [← exp_add]; simp
  constructor
  · linarith
  · nlinarith [exp_pos (0.000512 : ℝ)]

end Params
end LucasCost
end Econ

end
