/-
# Frozen statements: the Shimer puzzle and Baumol–Tobin

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch23.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Labor.ShimerPuzzle
public import EconLean.Macro.Monetary.BaumolTobin

@[expose] public section

namespace Econ.Audit

theorem frozen_shimer23_elasticity_eq (E : Econ.DMP.Economy) {r β θ : ℝ} (hr : 0 ≤ r)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (h : E.IsEquilibrium r β θ) :
    E.ylocus r β θ / (θ * (E.jc' r β θ / (1 - β))) =
      E.y / (E.y - E.b) * ((r + E.s + β * E.findRate θ) / (E.η * (r + E.s) + β * E.findRate θ)) :=
  E.elasticity_eq hr hβ0 hβ h

theorem frozen_shimer23_hasDerivAt_ylocus (E : Econ.DMP.Economy) (r β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (E.ylocus r β) (E.jc' r β θ / (1 - β)) θ :=
  E.hasDerivAt_ylocus r β hθ

theorem frozen_shimer23_bounds (E : Econ.DMP.Economy) {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β)
    (hβ : β < 1) (hy : 0 < E.y) (h : E.IsEquilibrium r β θ) :
    E.y / (E.y - E.b) < E.elasticity r β θ ∧ E.elasticity r β θ ≤ E.y / (E.η * (E.y - E.b)) :=
  E.elasticity_bounds hr hβ0 hβ hy h

theorem frozen_shimer23_calibrated (E : Econ.DMP.Economy) {r β θ : ℝ} (h : E.IsEquilibrium r β θ)
    (hy : E.y = 1) (hb : E.b = 2 / 5) (hη : E.η = 18 / 25) (hβ : β = 18 / 25) (hr : r = 3 / 250)
    (hs : E.s = 1 / 10) (hf : E.findRate θ = 271 / 200) :
    17 / 10 < E.elasticity r β θ ∧ E.elasticity r β θ < 7 / 4 :=
  E.shimer_calibrated h hy hb hη hβ hr hs hf

theorem frozen_shimer23_hm (E : Econ.DMP.Economy) {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β)
    (hβ : β < 1) (hy : 0 < E.y) (hb : 191 / 200 * E.y ≤ E.b) (h : E.IsEquilibrium r β θ) :
    22 < E.elasticity r β θ :=
  E.hm_volatility hr hβ0 hβ hy hb h

theorem frozen_shimer23_unemp (E : Econ.DMP.Economy) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt E.unemp (-(1 - E.η) * (1 - E.unemp θ) * E.unemp θ / θ) θ :=
  E.hasDerivAt_unemp hθ

theorem frozen_shimer23_rigid_gt (E : Econ.DMP.Economy) {r β θ θ' w : ℝ} (hr : 0 ≤ r)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (hy : 0 < E.y) (hθ : 0 < θ) (hw : E.b < w)
    (hjc : E.c * (r + E.s) * θ ^ E.η / E.A = E.y - w) (h : E.IsEquilibrium r β θ') :
    E.elasticity r β θ' < E.y / (E.η * (E.y - w)) :=
  E.rigid_gt hr hβ0 hβ hy hθ hw hjc h

theorem frozen_bt23_cost_lt (P : Econ.BaumolTobin.Params) {N : ℝ} (hN : 0 < N)
    (hne : N ≠ √(P.i * P.Y / (2 * P.b))) :
    P.b * √(P.i * P.Y / (2 * P.b)) + P.i * P.Y / (2 * √(P.i * P.Y / (2 * P.b))) <
      P.b * N + P.i * P.Y / (2 * N) :=
  P.cost_lt hN hne

theorem frozen_bt23_money_demand (P : Econ.BaumolTobin.Params) :
    P.Y / (2 * √(P.i * P.Y / (2 * P.b))) = √(P.b * P.Y / (2 * P.i)) :=
  P.money_demand

theorem frozen_bt23_income_elasticity (P : Econ.BaumolTobin.Params) :
    deriv (fun Y => √(P.b * Y / (2 * P.i))) P.Y * P.Y / √(P.b * P.Y / (2 * P.i)) = 1 / 2 :=
  P.income_elasticity_eq

theorem frozen_bt23_interest_elasticity (P : Econ.BaumolTobin.Params) :
    deriv (fun i => √(P.b * P.Y / (2 * i))) P.i * P.i / √(P.b * P.Y / (2 * P.i)) = -1 / 2 :=
  P.interest_elasticity_eq

theorem frozen_bt23_price_homogeneity (P : Econ.BaumolTobin.Params) {p : ℝ} (hp : 0 ≤ p) :
    √(p * P.b * (p * P.Y) / (2 * P.i)) = p * √(P.b * P.Y / (2 * P.i)) :=
  P.price_homogeneity hp

end Econ.Audit
