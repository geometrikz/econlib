/-
# Frozen statements: Mundell–Fleming and speculative attacks

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch31.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Open.MundellFleming
public import EconLean.Macro.Open.SpeculativeAttack

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_mflem31_floating_fiscal {a b c istar g g' m y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : Econ.MundellFleming.IsEq a b c istar g m y i e)
    (h' : Econ.MundellFleming.IsEq a b c istar g' m y' i' e') :
    y' = y ∧ e' - e = -(g' - g) / b :=
  Econ.MundellFleming.floating_fiscal_ineffective hb h h'

theorem frozen_mflem31_floating_monetary {a b c istar g m m' y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : Econ.MundellFleming.IsEq a b c istar g m y i e)
    (h' : Econ.MundellFleming.IsEq a b c istar g m' y' i' e') :
    y' - y = m' - m ∧ e' - e = (m' - m) / b :=
  Econ.MundellFleming.floating_monetary hb h h'

theorem frozen_mflem31_fixed_fiscal {a b c istar g g' ebar m m' y y' i i' : ℝ}
    (h : Econ.MundellFleming.IsEq a b c istar g m y i ebar)
    (h' : Econ.MundellFleming.IsEq a b c istar g' m' y' i' ebar) :
    y' - y = g' - g ∧ m' - m = g' - g :=
  Econ.MundellFleming.fixed_fiscal h h'

theorem frozen_mflem31_peg_credit_offset {a b c istar g ebar d d' R R' y y' i i' : ℝ}
    (h : Econ.MundellFleming.IsEq a b c istar g (d + R) y i ebar)
    (h' : Econ.MundellFleming.IsEq a b c istar g (d' + R') y' i' ebar) :
    y' = y ∧ R' - R = -(d' - d) :=
  Econ.MundellFleming.peg_credit_offset h h'

theorem frozen_spattack31_bubble_free (P : Econ.SpeculativeAttack.Params) {s : ℝ → ℝ}
    (hs : Differentiable ℝ s) (h : ∀ t, P.credit t - s t = -P.α * deriv s t) {B : ℝ}
    (hB : ∀ t, |s t - P.credit t| ≤ B) : s = P.shadow :=
  P.bubble_free hs h hB

theorem frozen_spattack31_continuousAt_iff (P : Econ.SpeculativeAttack.Params) (τ : ℝ) :
    ContinuousAt (P.sPath τ) τ ↔ τ = (P.sbar - P.d0 - P.α * P.μ) / P.μ :=
  P.continuousAt_iff τ

theorem frozen_spattack31_before_exhaustion (P : Econ.SpeculativeAttack.Params) :
    P.exhaustion - P.attackTime = P.α ∧ P.attackTime < P.exhaustion :=
  P.attack_before_exhaustion

theorem frozen_spattack31_reserve_loss (P : Econ.SpeculativeAttack.Params) :
    Tendsto (P.rPath P.attackTime) (𝓝[<] P.attackTime) (𝓝 (P.α * P.μ)) ∧
      P.rPath P.attackTime P.attackTime = 0 ∧ 0 < P.α * P.μ :=
  P.reserve_loss

theorem frozen_spattack31_bubble_free_after (P : Econ.SpeculativeAttack.Params) (τ : ℝ)
    {s : ℝ → ℝ} (hs : ∀ t, τ < t → DifferentiableAt ℝ s t)
    (h : ∀ t, τ < t → P.credit t - s t = -P.α * deriv s t) {B : ℝ}
    (hB : ∀ t, τ < t → |s t - P.credit t| ≤ B) :
    ∀ t, τ < t → s t = P.credit t + P.α * P.μ :=
  P.bubble_free_after τ hs h hB

theorem frozen_spattack31_isEqPath_iff (P : Econ.SpeculativeAttack.Params) (τ : ℝ) :
    ((∀ t, t ≠ τ → ∃ s', HasDerivAt (P.sPath τ) s' t ∧
        P.credit t + P.rPath τ t - P.sPath τ t = -P.α * s') ∧
      ContinuousAt (P.sPath τ) τ ∧ ∀ t, 0 ≤ P.rPath τ t) ↔
      τ = (P.sbar - P.d0 - P.α * P.μ) / P.μ :=
  P.isEqPath_iff τ

theorem frozen_spattack31_jump_signs (P : Econ.SpeculativeAttack.Params) (τ : ℝ) :
    (P.attackTime < τ → P.sbar < P.sPath τ τ) ∧ (τ < P.attackTime → P.sPath τ τ < P.sbar) :=
  ⟨P.jump_up_of_late, P.jump_down_of_early⟩

end Econ.Audit
