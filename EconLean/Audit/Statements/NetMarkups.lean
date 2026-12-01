/-
# Frozen statements: Hulten's theorem with markups (bridge B9)

Headline statements of `Bridges/Networks/Markups.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-net-markups.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
-/
module

public import EconLean.Bridges.Networks.Markups

@[expose] public section

namespace Econ.Audit

open Real Finset Econ.NetMarkups

/-- Pins the definitions. -/
theorem frozen_nm_defs {ι : Type*} [Fintype ι] (a A μ : ι → ℝ) (i : ι) (ω A₁ A₂ m : ℝ) :
    labor a μ i = (a i / μ i) / ∑ j, a j / μ j ∧
    logY a A μ = ∑ i, a i * log (A i * labor a μ i) ∧
    logYEff a A = ∑ i, a i * log (A i * a i) ∧
    sales a A μ i = μ i / A i * (A i * labor a μ i) ∧
    vLabor1 ω = ω ∧ vLabor2 ω = 1 - ω ∧
    vLogY ω A₁ A₂ = log A₂ + (1 - ω) * log (vLabor2 ω) + ω * log (A₁ * vLabor1 ω) ∧
    vSales1 ω A₁ = 1 / A₁ * (A₁ * vLabor1 ω) ∧ vGDP ω A₁ m = m * (vLabor2 ω + vSales1 ω A₁) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pins the equilibrium predicates. -/
theorem frozen_nm_eq_defs {ι : Type*} [Fintype ι] (a A μ l : ι → ℝ) (E ω A₁ l₁ l₂ p₁ C : ℝ) :
    (IsHEq a A μ l E ↔ (∀ i, μ i / A i * (A i * l i) = a i * E) ∧ ∑ i, l i = 1) ∧
    (IsVEq ω A₁ l₁ l₂ p₁ C ↔ p₁ = 1 / A₁ ∧ l₂ = (1 - ω) * C ∧ p₁ * (A₁ * l₁) = ω * C ∧
      C = l₂ + p₁ * (A₁ * l₁) ∧ l₁ + l₂ = 1) ∧
    (∀ m PY, IsVEqGDP ω A₁ m l₁ l₂ p₁ C PY ↔ IsVEq ω A₁ l₁ l₂ p₁ C ∧ PY = m * C) :=
  ⟨Iff.rfl, Iff.rfl, fun _ _ => Iff.rfl⟩

section Horizontal

variable {ι : Type*} [Fintype ι]

variable {a A μ : ι → ℝ}

theorem frozen_nm_sum_a_div_mu_pos [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) :
    0 < ∑ j, a j / μ j :=
  sum_a_div_mu_pos ha hμ

theorem frozen_nm_labor_pos [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) (i : ι) :
    0 < labor a μ i :=
  labor_pos ha hμ i

theorem frozen_nm_sum_labor [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) :
    ∑ i, labor a μ i = 1 :=
  sum_labor ha hμ

theorem frozen_nm_isHEq_labor [Nonempty ι] (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i)
    {l : ι → ℝ} {E : ℝ} (h : IsHEq a A μ l E) : l = labor a μ :=
  isHEq_labor ha hA hμ h

theorem frozen_nm_labor_isHEq [Nonempty ι] (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i) :
    IsHEq a A μ (labor a μ) (1 / ∑ j, a j / μ j) :=
  labor_isHEq ha hA hμ

theorem frozen_nm_salesShare_eq [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i) (i : ι) :
    sales a A μ i / ∑ j, sales a A μ j = a i :=
  salesShare_eq ha h1 hA hμ i

theorem frozen_nm_hulten_markups [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i)
    {A' : ι → ℝ} (hA : ∀ i, 0 < A i) (hA' : ∀ i, 0 < A' i) :
    logY a A' μ - logY a A μ = ∑ i, a i * (log (A' i) - log (A i)) :=
  hulten_markups ha hμ hA hA'

theorem frozen_nm_logY_sub_efficient [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i)
    (hA : ∀ i, 0 < A i) :
    logY a A μ - logYEff a A = ∑ i, a i * log (labor a μ i / a i) :=
  logY_sub_efficient ha hμ hA

theorem frozen_nm_misallocation_le [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hμ : ∀ i, 0 < μ i) (hA : ∀ i, 0 < A i) : logY a A μ ≤ logYEff a A :=
  misallocation_le ha h1 hμ hA

theorem frozen_nm_misallocation_eq_iff [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hμ : ∀ i, 0 < μ i) (hA : ∀ i, 0 < A i) :
    logY a A μ = logYEff a A ↔ ∀ i j, μ i = μ j :=
  misallocation_eq_iff ha h1 hμ hA

theorem frozen_nm_logYEff_eq (H : Econ.Hulten.Horizontal ι) : logYEff H.a H.A = log H.maxOutput :=
  logYEff_eq H

theorem frozen_nm_logY_eq_log_output [Nonempty ι] (H : Econ.Hulten.Horizontal ι) (hμ : ∀ i, 0 < μ i) :
    logY H.a H.A μ = log (H.output (labor H.a μ)) :=
  logY_eq_log_output H hμ

end Horizontal

section Vertical

variable {ω A₁ A₂ μ : ℝ}

theorem frozen_nm_isVEq_labor {ω A₁ l₁ l₂ p₁ C : ℝ} (hA₁ : 0 < A₁) (h : IsVEq ω A₁ l₁ l₂ p₁ C) :
    l₁ = ω ∧ l₂ = 1 - ω ∧ C = 1 :=
  isVEq_labor hA₁ h

theorem frozen_nm_vEq_shares {ω A₁ μ l₁ l₂ p₁ C PY : ℝ} (hA₁ : 0 < A₁)
    (h : IsVEqGDP ω A₁ μ l₁ l₂ p₁ C PY) :
    PY = μ ∧ p₁ * (A₁ * l₁) / PY = ω / μ ∧ p₁ * (A₁ * l₁) / C = ω :=
  vEq_shares hA₁ h

theorem frozen_nm_vEq_exists {ω A₁ μ : ℝ} (hA₁ : 0 < A₁) (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) :
    IsVEqGDP ω A₁ μ ω (1 - ω) (1 / A₁) 1 μ ∧ 0 < ω ∧ 0 < 1 - ω ∧ 0 < μ :=
  vEq_exists hA₁ hω0 hω1 hμ

theorem frozen_nm_vEq_closed_forms {ω A₁ μ l₁ l₂ p₁ C PY : ℝ} (hA₁ : 0 < A₁)
    (h : IsVEqGDP ω A₁ μ l₁ l₂ p₁ C PY) :
    vSales1 ω A₁ = p₁ * (A₁ * l₁) ∧ vGDP ω A₁ μ = PY :=
  vEq_closed_forms hA₁ h

theorem frozen_nm_vSalesShare1 (hA₁ : 0 < A₁) (hμ : 0 < μ) : vSales1 ω A₁ / vGDP ω A₁ μ = ω / μ :=
  vSalesShare1 hA₁ hμ

theorem frozen_nm_vCostShare1 (hA₁ : 0 < A₁) : vSales1 ω A₁ / (vLabor2 ω + vSales1 ω A₁) = ω :=
  vCostShare1 hA₁

theorem frozen_nm_vHulten (hω : 0 < ω) (hA₁ : 0 < A₁) (t : ℝ) :
    vLogY ω (A₁ * exp t) A₂ - vLogY ω A₁ A₂ = ω * t :=
  vHulten hω hA₁ t

theorem frozen_nm_vHulten2 (hA₂ : 0 < A₂) (t : ℝ) :
    vLogY ω A₁ (A₂ * exp t) - vLogY ω A₁ A₂ = t :=
  vHulten2 hA₂ t

theorem frozen_nm_vLogY_eq (V : Econ.Hulten.Vertical) : vLogY V.ω V.A₁ V.A₂ = log V.maxOutput :=
  vLogY_eq V

theorem frozen_nm_vElasticity_eq_mul (hA₁ : 0 < A₁) (hμ : 0 < μ) :
    ω = μ * (vSales1 ω A₁ / vGDP ω A₁ μ) :=
  vElasticity_eq_mul hA₁ hμ

theorem frozen_nm_vHulten_fails_iff (hω : 0 < ω) (hA₁ : 0 < A₁) (hμ : 0 < μ) :
    vSales1 ω A₁ / vGDP ω A₁ μ = ω ↔ μ = 1 :=
  vHulten_fails_iff hω hA₁ hμ

theorem frozen_nm_vSales_lt_elasticity (hω : 0 < ω) (hA₁ : 0 < A₁) (hμ : 1 < μ) :
    vSales1 ω A₁ / vGDP ω A₁ μ < ω :=
  vSales_lt_elasticity hω hA₁ hμ

end Vertical

end Econ.Audit
