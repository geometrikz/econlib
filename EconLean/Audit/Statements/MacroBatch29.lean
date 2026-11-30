/-
# Frozen statements: perpetual youth and prices versus quantities

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch29.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.OLG.PerpetualYouth
public import EconLean.Macro.Climate.PricesVsQuantities

@[expose] public section

namespace Econ.Audit

theorem frozen_pyouth29_consumption_rule {β R φ c0 W : ℝ} (hR : 0 < R) (hβφ0 : 0 < β * φ)
    (hβφ1 : β * φ < 1) :
    HasSum (fun k : ℕ => (φ / R) ^ k * (c0 * (β * R) ^ k)) W ↔ c0 = (1 - β * φ) * W :=
  Econ.PerpetualYouth.consumption_rule hR hβφ0 hβφ1

theorem frozen_pyouth29_wealth_effect {φ R Δ : ℝ} (hR : 0 < R) (T : ℕ) :
    Δ - (φ / R) ^ T * (R ^ T * Δ) = Δ * (1 - φ ^ T) :=
  Econ.PerpetualYouth.wealth_effect hR T

theorem frozen_pyouth29_ricardian_iff {φ R Δ : ℝ} (hR : 0 < R) (hφ0 : 0 < φ) (hΔ : Δ ≠ 0)
    {T : ℕ} (hT : 0 < T) : Δ - (φ / R) ^ T * (R ^ T * Δ) = 0 ↔ φ = 1 :=
  Econ.PerpetualYouth.ricardian_iff hR hφ0 hΔ hT

theorem frozen_pyouth29_agg_euler {β R φ : ℝ} (hR : 0 < R) (hφ : 0 < φ)
    (P : Econ.PerpetualYouth.AggPath β R φ) (t : ℕ) :
    P.C (t + 1) = β * R * P.C t - (1 - β * φ) * (1 - φ) / φ * P.A (t + 1) :=
  Econ.PerpetualYouth.agg_euler hR hφ P t

theorem frozen_weitzman29_formula {ι : Type*} [Fintype ι] (D : Econ.Weitzman.ShockDist ι)
    {b1 b c1 c : ℝ} (hc : 0 < c) :
    Econ.Weitzman.EWp D b1 b c1 c (c1 + c * Econ.Weitzman.qhat b1 b c1 c) -
        Econ.Weitzman.EWq D b1 b c1 c (Econ.Weitzman.qhat b1 b c1 c) =
      D.σ2 * (c - b) / (2 * c ^ 2) :=
  Econ.Weitzman.weitzman D hc

theorem frozen_weitzman29_prices_better_iff {ι : Type*} [Fintype ι]
    (D : Econ.Weitzman.ShockDist ι) {b1 b c1 c : ℝ} (hc : 0 < c) (hσ : 0 < D.σ2) :
    Econ.Weitzman.EWq D b1 b c1 c (Econ.Weitzman.qhat b1 b c1 c) <
        Econ.Weitzman.EWp D b1 b c1 c (c1 + c * Econ.Weitzman.qhat b1 b c1 c) ↔ b < c :=
  Econ.Weitzman.prices_better_iff D hc hσ

theorem frozen_weitzman29_best_quantity {ι : Type*} [Fintype ι] (D : Econ.Weitzman.ShockDist ι)
    {b1 b c1 c : ℝ} (hb : 0 < b) (hc : 0 < c) {q : ℝ} (hq : q ≠ Econ.Weitzman.qhat b1 b c1 c) :
    Econ.Weitzman.EWq D b1 b c1 c q <
      Econ.Weitzman.EWq D b1 b c1 c (Econ.Weitzman.qhat b1 b c1 c) :=
  Econ.Weitzman.best_quantity D hb hc hq

end Econ.Audit
