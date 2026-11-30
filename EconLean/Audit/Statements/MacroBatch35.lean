/-
# Frozen statements: menu costs and Caplin–Spulber neutrality

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch35.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.NK.MenuCosts
public import EconLean.Macro.NK.CaplinSpulber

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_menu35_flex_neutral (P : Econ.MenuCosts.Params) {m : ℝ} (hm : 0 < m) :
    Econ.MenuCosts.Params.output (P.pstar m / m) = 1 - P.rstar :=
  P.flex_neutral hm

theorem frozen_menu35_ratio (P : Econ.MenuCosts.Params) :
    Tendsto (fun m => P.socialGain m / P.privateGain m) (𝓝[<] P.m0) atTop :=
  P.ratio_tendsto

theorem frozen_menu35_paym (P : Econ.MenuCosts.Params) (K : ℝ) : ∃ z0 > 0, ∀ z, 0 < z → z < z0 →
    ∃ m, P.Contraction m ∧ m < P.m0 ∧ P.privateGain m < z ∧ K * z < P.socialGain m :=
  P.paym K

theorem frozen_cs35_neutrality (P : Econ.CaplinSpulber.Params) (m0 : ℝ) (k : ℕ → ℕ)
    {x0 : Fin P.N → ℝ} (h : P.IsGrid x0) (t : ℕ) :
    P.priceLevel m0 k x0 (t + 1) - P.priceLevel m0 k x0 t =
        P.money m0 k (t + 1) - P.money m0 k t ∧
      P.output m0 k x0 t = -(P.s + P.δ * ((P.N : ℝ) + 1) / 2) :=
  P.neutrality m0 k h t

theorem frozen_cs35_sticky (P : Econ.CaplinSpulber.Params) (m : ℝ) {x : Fin P.N → ℝ}
    (hx : P.IsGrid x) :
    (∃! i, (m + P.δ) + P.ssStep x i ≠ m + x i) ∧
      ∀ i, (m + P.δ) + P.ssStep x i = m + x i ∨
        (m + P.δ) + P.ssStep x i = m + x i + P.N * P.δ :=
  P.sticky_or_reset m hx

end Econ.Audit
