/-
# Frozen statements: perils of Taylor rules and the Krugman liquidity trap

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch33.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.NK.TaylorPerils
public import EconLean.Macro.Monetary.KrugmanTrap

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_bsgu33_steady_iff (P : Econ.TaylorPerils.Params) (π : ℝ) :
    P.r + π = max 0 (P.r + P.πs + P.φ * (π - P.πs)) ↔ π = P.πs ∨ π = -P.r :=
  P.steady_iff π

theorem frozen_bsgu33_hits_trap (P : Econ.TaylorPerils.Params) {p : ℕ → ℝ}
    (hp : ∀ t, P.r + p (t + 1) = max 0 (P.r + P.πs + P.φ * (p t - P.πs)))
    (h0 : p 0 < P.πs) : ∃ T, ∀ t, T ≤ t → p t = -P.r :=
  P.hits_trap hp h0

theorem frozen_bsgu33_indeterminacy (P : Econ.TaylorPerils.Params) (π0 : ℝ) (h : π0 < P.πs) :
    ∃ p, P.IsEqPath p ∧ p 0 = π0 ∧ Tendsto p atTop (𝓝 (-P.r)) :=
  P.indeterminacy π0 h

theorem frozen_bsgu33_local_determinacy (P : Econ.TaylorPerils.Params) :
    ∃ ε > 0, ∀ p, P.IsEqPath p → (∀ t, |p t - P.πs| < ε) → ∀ t, p t = P.πs :=
  P.local_determinacy

theorem frozen_krugman33_isEq_iff (P : Econ.KrugmanTrap.Params) {M Ms : ℝ} (hM : 0 < M)
    (hMs : 0 < Ms) (p i : ℝ) :
    (0 < p ∧ 0 ≤ i ∧ p * P.Y ≤ M ∧ i * (M - p * P.Y) = 0 ∧ (1 + i) * P.β * p * P.Y = Ms) ↔
      (M < Ms / P.β ∧ p = M / P.Y ∧ 1 + i = Ms / (P.β * M)) ∨
        (Ms / P.β ≤ M ∧ p = Ms / (P.β * P.Y) ∧ i = 0) :=
  P.isEq_iff hM hMs p i

theorem frozen_krugman33_current_irrelevant (P : Econ.KrugmanTrap.Params)
    {M M' Ms p p' i i' : ℝ} (hM : 0 < M) (hMs : 0 < Ms) (hle : Ms / P.β ≤ M) (hle' : M ≤ M')
    (h : P.IsEq M Ms p i) (h' : P.IsEq M' Ms p' i') : p = p' ∧ i = 0 ∧ i' = 0 :=
  P.trap_current_irrelevant hM hMs hle hle' h h'

theorem frozen_krugman33_expected_mono (P : Econ.KrugmanTrap.Params) {M Ms Ms' p p' i i' : ℝ}
    (hM : 0 < M) (hMs : 0 < Ms) (hlt : Ms < Ms') (hle : Ms' / P.β ≤ M)
    (h : P.IsEq M Ms p i) (h' : P.IsEq M Ms' p' i') : p < p' :=
  P.trap_expected_mono hM hMs hlt hle h h'

theorem frozen_krugman33_escape (P : Econ.KrugmanTrap.Params) {M Ms p i : ℝ} (hM : 0 < M)
    (hMs : 0 < Ms) (h : P.IsEq M Ms p i) : 0 < i ↔ P.β * M < Ms :=
  P.escape_iff hM hMs h

end Econ.Audit
