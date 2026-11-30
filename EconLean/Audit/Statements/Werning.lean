/-
# Frozen statements: Werning's as-if result (zero liquidity)

Headline statements of `Bridges/Representative/Werning.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-werning.md`). Each statement is closed by the library theorem, so
this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Representative.Werning

@[expose] public section

namespace Econ.Audit

open Econ Finset Real Werning Werning.Economy

namespace WerningFrozen

variable {G E : Type*} [Fintype G] [Fintype E] (M : Economy G E)

theorem frozen_wer_isZLPrice_iff [Nonempty E] (g : G) (p : ℝ) :
    M.IsZLPrice g p ↔ p = univ.sup' univ_nonempty (M.v g) :=
  M.isZLPrice_iff g p

theorem frozen_wer_v_eq (g : G) (e : E) :
    M.v g e = M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) *
      ∑ e', M.T g g' e e' * (M.s e' / M.s e) ^ (-M.σ) :=
  M.v_eq g e

theorem frozen_wer_as_if [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, M.κ g g' e = κ₀ e) (g : G) :
    M.q g = univ.sup' univ_nonempty κ₀ * (M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ)) :=
  M.as_if κ₀ hκ g

theorem frozen_wer_as_if_of_acyclical [Nonempty E] (T₀ : E → E → ℝ) (hT : ∀ g g', M.T g g' = T₀)
    (g : G) :
    M.q g = univ.sup' univ_nonempty (fun e => ∑ e', T₀ e e' * (M.s e' / M.s e) ^ (-M.σ)) *
      M.qRA g :=
  M.as_if_of_acyclical T₀ hT g

theorem frozen_wer_no_risk [Nonempty E] (hκ : ∀ g g' e, M.κ g g' e = 1) (g : G) :
    M.q g = M.qRA g :=
  M.no_risk hκ g

theorem frozen_wer_betaHat_ge [Nonempty E] [Nonempty G] (κ₀ : E → ℝ)
    (hκ : ∀ g g' e, M.κ g g' e = κ₀ e) : 1 ≤ univ.sup' univ_nonempty κ₀ :=
  M.betaHat_ge κ₀ hκ

theorem frozen_wer_betaHat_gt [Nonempty E] [Nonempty G] (κ₀ : E → ℝ)
    (hκ : ∀ g g' e, M.κ g g' e = κ₀ e)
    (hfall : ∀ e₀, (∀ e, M.s e ≤ M.s e₀) → ∃ e', M.s e' < M.s e₀ ∧ ∀ g g', 0 < M.T g g' e₀ e') :
    1 < univ.sup' univ_nonempty κ₀ :=
  M.betaHat_gt κ₀ hκ hfall

theorem frozen_wer_more_risk_ge [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, κ₀ e ≤ M.κ g g' e)
    (g : G) : univ.sup' univ_nonempty κ₀ * M.qRA g ≤ M.q g :=
  M.more_risk_ge κ₀ hκ g

theorem frozen_wer_countercyclical_ge [Nonempty E] (κ₀ : E → ℝ) {e₀ : E}
    (he₀ : ∀ e, κ₀ e ≤ κ₀ e₀) (g : G) (d : G → ℝ) (hd : ∀ g', M.κ g g' e₀ = κ₀ e₀ + d g')
    (hcov : 0 ≤ ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) * d g') :
    univ.sup' univ_nonempty κ₀ * M.qRA g ≤ M.q g :=
  M.countercyclical_ge κ₀ he₀ g d hd hcov

end WerningFrozen

end Econ.Audit
