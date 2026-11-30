/-
# Frozen statements: Tobin's q (Hayashi) and unpleasant monetarist arithmetic

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch24.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Investment.TobinQ
public import EconLean.Macro.Monetary.UnpleasantArithmetic

@[expose] public section

namespace Econ.Audit

open Finset Filter Topology

theorem frozen_tq24_value_identity (M : Econ.TobinQ.Firm) (p : Econ.TobinQ.Path)
    (h : M.SatisfiesFOC p) (T : ℕ) :
    ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t + M.β ^ T * (p.lam T * p.K (T + 1)) =
      (p.FK 0 - p.φK 0 + (1 - M.δ) * p.lam 0) * p.K 0 +
        ∑ t ∈ range (T + 1), M.β ^ t * M.rent p t :=
  M.value_identity p h T

theorem frozen_tq24_euler (f : ℝ → ℝ → ℝ) {x y fx fy : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → f (t * x) (t * y) = t * f x y)
    (hf : HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2)
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) :
    f x y = fx * x + fy * y :=
  Econ.TobinQ.euler_of_homogeneous hhom hf

theorem frozen_tq24_hayashi_exdiv (M : Econ.TobinQ.Firm) (p : Econ.TobinQ.Path)
    (h : M.SatisfiesFOC p)
    (hF : ∀ t, M.F (p.K t) (p.L t) = p.FK t * p.K t + p.FL t * p.L t)
    (hφ : ∀ t, M.φ (p.I t) (p.K t) = p.φI t * p.I t + p.φK t * p.K t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ range T, M.β ^ (t + 1) * M.cash p (t + 1)) atTop
      (𝓝 (p.lam 0 * p.K 1)) :=
  M.hayashi_exdiv p h hF hφ htv

theorem frozen_tq24_q_investment_observable (M : Econ.TobinQ.Firm) (p : Econ.TobinQ.Path)
    (h : M.SatisfiesFOC p) {χ : ℝ} (hχ : χ ≠ 0) (hφI : p.φI 0 = χ * p.I 0 / p.K 0)
    (hF : ∀ t, M.F (p.K t) (p.L t) = p.FK t * p.K t + p.FL t * p.L t)
    (hφ : ∀ t, M.φ (p.I t) (p.K t) = p.φI t * p.I t + p.φK t * p.K t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0))
    (hK1 : p.K 1 ≠ 0) {V : ℝ}
    (hV : Tendsto (fun T => ∑ t ∈ range T, M.β ^ (t + 1) * M.cash p (t + 1)) atTop (𝓝 V)) :
    p.I 0 / p.K 0 = (V / p.K 1 - 1) / χ :=
  M.q_investment_observable p h hχ hφI hF hφ htv hK1 hV

theorem frozen_tq24_user_cost (M : Econ.TobinQ.Firm) (p : Econ.TobinQ.Path)
    (h : M.SatisfiesFOC p) (hI : ∀ t, p.φI t = 0) (hK : ∀ t, p.φK t = 0) {r : ℝ} (hr : -1 < r)
    (hβ : M.β = 1 / (1 + r)) (t : ℕ) : p.FK (t + 1) = r + M.δ :=
  M.user_cost p h hI hK hr hβ t

theorem frozen_ua24_steady_iff (P : Econ.UnpleasantArithmetic.Params) (s : ℕ → ℝ) (T : ℕ) :
    (∀ t, T ≤ t → P.debtPath s t = P.debtPath s T) ↔
      ∀ t, T ≤ t → s t = P.d + (P.R - 1) * P.debtPath s T :=
  P.steady_iff s T

theorem frozen_ua24_inflation_iff (P : Econ.UnpleasantArithmetic.Params) {s π : ℝ}
    (hs : s < P.h) (hπ : -1 < π) :
    P.h * (1 - 1 / (P.G * (1 + π))) = s ↔ π = P.h / (P.G * (P.h - s)) - 1 :=
  P.inflation_iff hs hπ

theorem frozen_ua24_unpleasant (P : Econ.UnpleasantArithmetic.Params) (hR1 : 1 < P.R)
    {s s' : ℕ → ℝ} {T : ℕ} (hle : ∀ t < T, s' t ≤ s t) (hlt : ∃ t < T, s' t < s t)
    {π π' : ℝ} (hπ : -1 < π) (hπ' : -1 < π')
    (h : P.seign π = P.d + (P.R - 1) * P.debtPath s T)
    (h' : P.seign π' = P.d + (P.R - 1) * P.debtPath s' T) : π < π' :=
  P.unpleasant hR1 hle hlt hπ hπ' h h'

theorem frozen_ua24_pleasant_if_R_lt_one (P : Econ.UnpleasantArithmetic.Params) (hR1 : P.R < 1)
    {s s' : ℕ → ℝ} {T : ℕ} (hle : ∀ t < T, s' t ≤ s t) (hlt : ∃ t < T, s' t < s t)
    {π π' : ℝ} (hπ : -1 < π) (hπ' : -1 < π')
    (h : P.seign π = P.d + (P.R - 1) * P.debtPath s T)
    (h' : P.seign π' = P.d + (P.R - 1) * P.debtPath s' T) : π' < π :=
  P.pleasant_if_R_lt_one hR1 hle hlt hπ hπ' h h'

end Econ.Audit
