/-
# Frozen statements: Cagan hyperinflation and Mortensen–Pissarides job destruction

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch25.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Monetary.Cagan
public import EconLean.Macro.Labor.EndogenousSeparation

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_cagan25_forward {α : ℝ} (hα : 0 < α) {m p : ℕ → ℝ}
    (h : ∀ t, m t - p t = -α * (p (t + 1) - p t)) (t : ℕ)
    (hsum : Summable fun k => (α / (1 + α)) ^ k * m (t + k))
    (htv : Tendsto (fun n => (α / (1 + α)) ^ n * p (t + n)) atTop (𝓝 0)) :
    HasSum (fun k => (1 - α / (1 + α)) * ((α / (1 + α)) ^ k * m (t + k))) (p t) :=
  Econ.Cagan.hasSum_forward hα h t hsum htv

theorem frozen_cagan25_constant_growth {α : ℝ} (hα : 0 < α) (m0 μ : ℝ) (t : ℕ) :
    HasSum (fun k => (1 - Econ.Cagan.lam α) *
      (Econ.Cagan.lam α ^ k * (m0 + μ * ((t + k : ℕ) : ℝ)))) (m0 + μ * t + α * μ) :=
  Econ.Cagan.constant_growth_fundamental hα m0 μ t

theorem frozen_cagan25_bubble_converse {α : ℝ} (hα : 0 < α) {m p q : ℕ → ℝ}
    (h : Econ.Cagan.IsEq α m p) (hq : Econ.Cagan.IsEq α m q) (t : ℕ) :
    q t = p t + (q 0 - p 0) * (Econ.Cagan.lam α)⁻¹ ^ t :=
  Econ.Cagan.bubble_converse hα h hq t

theorem frozen_cagan25_announcement {α : ℝ} (hα : 0 < α) {m m' p p' : ℕ → ℝ}
    (h : Econ.Cagan.IsEq α m p) (h' : Econ.Cagan.IsEq α m' p') {B : ℝ}
    (hm : ∀ t, |m t| ≤ B) (hm' : ∀ t, |m' t| ≤ B) (hp : ∀ t, |p t| ≤ B)
    (hp' : ∀ t, |p' t| ≤ B) (t : ℕ) (hle : ∀ k, m (t + k) ≤ m' (t + k))
    (hlt : ∃ k, 0 < k ∧ m (t + k) < m' (t + k)) : p t < p' t :=
  Econ.Cagan.announcement hα h h' hm hm' hp hp' t hle hlt

theorem frozen_cagan25_laffer {α : ℝ} (hα : 0 < α) {μ : ℝ} (hμ : μ ≠ 1 / α) :
    μ * Real.exp (-α * μ) < 1 / α * Real.exp (-α * (1 / α)) :=
  Econ.Cagan.seign_lt hα hμ

theorem frozen_mp25_existsUnique (P : Econ.MPSeparation.Params) {b : ℝ} (hb : b < 1)
    (hlow : P.gap b 0 < 0) : ∃! q : ℝ × ℝ, P.IsEq b q.1 q.2 :=
  P.existsUnique_eq hb hlow

theorem frozen_mp25_isEq_iff (P : Econ.MPSeparation.Params) {b R θ : ℝ} :
    P.IsEq b R θ ↔ 0 < R ∧ R < 1 ∧ P.gap b R = 0 ∧ θ = P.thetaJC R :=
  P.isEq_iff

theorem frozen_mp25_benefits_unemployment (P : Econ.MPSeparation.Params) {b b' R R' : ℝ}
    (hbb : b < b') (hR : 0 < R ∧ R < 1 ∧ P.gap b R = 0)
    (hR' : 0 < R' ∧ R' < 1 ∧ P.gap b' R' = 0) :
    P.unemp R (P.thetaJC R) < P.unemp R' (P.thetaJC R') :=
  P.benefits_raise_unemployment hbb hR hR'

theorem frozen_mp25_productivity (P : Econ.MPSeparation.Params) {b p p' R R' : ℝ} (hb : 0 < b)
    (hp : 0 < p) (hpp : p < p') (hR : 0 < R ∧ R < 1 ∧ P.gap (b / p) R = 0)
    (hR' : 0 < R' ∧ R' < 1 ∧ P.gap (b / p') R' = 0) :
    R' < R ∧ P.thetaJC R < P.thetaJC R' :=
  P.productivity_lowers_destruction hb hp hpp hR hR'

end Econ.Audit
