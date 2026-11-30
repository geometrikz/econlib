/-
# Frozen statements: the capital levy and escape-clause currency crises

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch32.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Fiscal.CapitalLevy
public import EconLean.Macro.Open.EscapeClause

@[expose] public section

namespace Econ.Audit

open Set

theorem frozen_levy32_ramsey (P : Econ.CapitalLevy.Params) :
    P.τstar ∈ Icc (0 : ℝ) 1 ∧ ∀ τ : ℝ, τ ≠ P.τstar → P.V τ < P.V P.τstar :=
  P.ramsey_opt

theorem frozen_levy32_time_inconsistent (P : Econ.CapitalLevy.Params) :
    ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 → P.W τ (P.kOf P.τstar) < P.W 1 (P.kOf P.τstar) :=
  P.time_inconsistent

theorem frozen_levy32_isSPE_iff (P : Econ.CapitalLevy.Params) (σ : ℝ → ℝ) (k : ℝ) :
    ((∀ k', 0 ≤ k' → σ k' ∈ Icc (0 : ℝ) 1 ∧
        ∀ τ' ∈ Icc (0 : ℝ) 1, P.W τ' k' ≤ P.W (σ k') k') ∧
      0 ≤ k ∧ ∀ k', 0 ≤ k' → P.hh (σ k') k' ≤ P.hh (σ k) k) ↔
      (∀ k', 0 ≤ k' → σ k' ∈ Icc (0 : ℝ) 1) ∧ (∀ k', 0 < k' → σ k' = 1) ∧ k = 0 :=
  P.isSPE_iff σ k

theorem frozen_levy32_welfare (P : Econ.CapitalLevy.Params) : P.V 1 = 0 ∧ 0 < P.V P.τstar :=
  P.welfare_loss

theorem frozen_escape32_isEq_iff (P : Econ.EscapeClause.Params) (πe : ℝ) :
    (∀ π, P.G πe πe ≤ P.G πe π) ↔
      (πe = 0 ∧ P.α ^ 2 * P.z ^ 2 / (P.α ^ 2 + P.β) ≤ P.C) ∨
        (πe = P.α * P.z / P.β ∧ P.C ≤ P.α ^ 2 * (P.α ^ 2 + P.β) * P.z ^ 2 / P.β ^ 2) :=
  P.isEq_iff πe

theorem frozen_escape32_multiple (P : Econ.EscapeClause.Params) :
    (P.IsEq 0 ∧ P.IsEq P.πdev) ↔ P.cPeg ≤ P.C ∧ P.C ≤ P.cDev :=
  P.multiple_iff

theorem frozen_escape32_threshold (P : Econ.EscapeClause.Params) : P.cPeg < P.cDev :=
  P.threshold_lt

theorem frozen_escape32_exists (P : Econ.EscapeClause.Params) : ∃ πe, P.IsEq πe :=
  P.exists_eq

theorem frozen_levy32_spe_loss (P : Econ.CapitalLevy.Params) {σ : ℝ → ℝ} {k : ℝ}
    (h : P.IsSPE σ k) : P.W (σ k) k < P.V P.τstar :=
  P.spe_loss h

end Econ.Audit
