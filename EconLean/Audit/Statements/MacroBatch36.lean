/-
# Frozen statements: cost of business cycles and the equity premium puzzle

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch36.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Consumption.LucasCost
public import EconLean.Macro.Consumption.EquityPremiumPuzzle

@[expose] public section

namespace Econ.Audit

open MeasureTheory ProbabilityTheory Real

theorem frozen_lucas36_compensation (P : Econ.LucasCost.Params) {lam : ℝ} (hl : -1 < lam) :
    P.W lam = P.u P.cbar ↔ lam = exp (P.γ * P.σ ^ 2 / 2) - 1 :=
  P.compensation_iff hl

theorem frozen_lucas36_number (P : Econ.LucasCost.Params) (hγ : P.γ = 1) (hσ : P.σ = 0.032)
    {lam : ℝ} (hl : -1 < lam) (h : P.W lam = P.u P.cbar) : 0.000512 ≤ lam ∧ lam < 0.000513 :=
  P.lucas_number hγ hσ hl h

theorem frozen_epp36_premium (P : Econ.EquityPremiumPuzzle.Params) {a b : ℝ}
    (h : P.Priced a b) :
    log (∫ z, exp (a + b * z) ∂(gaussianReal 0 1)) - log P.Rf = P.γ * P.σ * b :=
  P.premium h

theorem frozen_epp36_equity_puzzle (P : Econ.EquityPremiumPuzzle.Params) {a : ℝ}
    (hσ : P.σ = 0.036) (h : P.Priced a 0.167)
    (hprem : 0.06 ≤ log (∫ z, exp (a + 0.167 * z) ∂(gaussianReal 0 1)) - log P.Rf) :
    0.06 / (0.036 * 0.167) ≤ P.γ :=
  P.equity_premium_puzzle hσ h hprem

theorem frozen_epp36_riskfree_puzzle (P : Econ.EquityPremiumPuzzle.Params)
    (hg : 0.0172 ≤ P.g) (hσ : P.σ = 0.036) (hγ1 : 10 ≤ P.γ) (hγ2 : P.γ ≤ 20)
    (hrf : log P.Rf ≤ 0.01) : 1.07 < P.β :=
  P.riskfree_rate_puzzle hg hσ hγ1 hγ2 hrf

end Econ.Audit
