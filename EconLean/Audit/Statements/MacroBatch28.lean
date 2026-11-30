/-
# Frozen statements: deficit finance and the inflation Laffer curve

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch28.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Monetary.LafferDynamics
public import EconLean.Macro.Monetary.SeigniorageSteady

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_lafferdyn28_fixed_iff (P : Econ.LafferDynamics.Params) {π : ℝ} (hπ : 0 < π) :
    P.F π = π ↔ π = P.πL ∨ π = P.πH :=
  P.fixed_iff hπ

theorem frozen_lafferdyn28_order (P : Econ.LafferDynamics.Params) :
    1 < P.πL ∧ P.πL < P.πH ∧ P.γ2 * P.πH < P.γ1 - P.g :=
  ⟨P.one_lt_πL, P.πL_lt_πH, P.πH_lt'⟩

theorem frozen_lafferdyn28_deriv (P : Econ.LafferDynamics.Params) :
    deriv P.F P.πL = P.πH / P.πL ∧ 1 < P.πH / P.πL ∧
      deriv P.F P.πH = P.πL / P.πH ∧ 0 < P.πL / P.πH ∧ P.πL / P.πH < 1 :=
  P.deriv_F

theorem frozen_lafferdyn28_isEq_iff (P : Econ.LafferDynamics.Params) {π : ℕ → ℝ} :
    (∀ t, 0 < π t ∧ P.γ2 * π t < P.γ1 - P.g ∧
        π (t + 1) = (P.γ1 + P.γ2 - P.g - P.γ1 / π t) / P.γ2) ↔
      P.πL ≤ π 0 ∧ P.γ2 * π 0 < P.γ1 - P.g ∧ π = P.orbit (π 0) :=
  P.isEq_iff

theorem frozen_lafferdyn28_tendsto (P : Econ.LafferDynamics.Params) {π : ℕ → ℝ}
    (h : P.IsEq π) (hne : π 0 ≠ P.πL) : Tendsto π atTop (𝓝 P.πH) :=
  P.tendsto_πH h hne

theorem frozen_lafferdyn28_comparative_statics (P Q : Econ.LafferDynamics.Params)
    (h1 : P.γ1 = Q.γ1) (h2 : P.γ2 = Q.γ2) (hg : P.g < Q.g) : P.πL < Q.πL ∧ Q.πH < P.πH :=
  Econ.LafferDynamics.comparative_statics P Q h1 h2 hg

theorem frozen_seignss28_two {α d : ℝ} (hα : 0 < α) (hd : 0 < d)
    (hdmax : d < 1 / (α * Real.exp 1)) :
    ∃ μL μH, 0 < μL ∧ μL < 1 / α ∧ 1 / α < μH ∧ μL * Real.exp (-α * μL) = d ∧
      μH * Real.exp (-α * μH) = d ∧ ∀ μ, μ * Real.exp (-α * μ) = d → μ = μL ∨ μ = μH :=
  Econ.SeigniorageSteady.two_steady_states hα hd hdmax

theorem frozen_seignss28_none {α d : ℝ} (hα : 0 < α) (hd : 1 / (α * Real.exp 1) < d) (μ : ℝ) :
    μ * Real.exp (-α * μ) ≠ d :=
  Econ.SeigniorageSteady.no_steady_state hα hd μ

end Econ.Audit
