/-
# Frozen statements: Malthusian dynamics

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch37.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Growth.Malthus
public import EconLean.Macro.Growth.Kremer

@[expose] public section

namespace Econ.Audit

open Filter Topology Real Set

theorem frozen_malthus37_tendsto_income (P : Econ.Malthus.Params) {a ℓ : ℕ → ℝ}
    (h : P.IsPath a ℓ) : Tendsto (P.x a ℓ) atTop (𝓝 P.xstar) :=
  P.tendsto_income h

theorem frozen_malthus37_trap (P : Econ.Malthus.Params) (hg0 : P.g = 0) {a ℓ : ℕ → ℝ}
    (h : P.IsPath a ℓ) : Tendsto (fun t => exp (P.x a ℓ t)) atTop (𝓝 P.ybar) :=
  P.malthusian_trap hg0 h

theorem frozen_malthus37_better_technology (P : Econ.Malthus.Params) (hg0 : P.g = 0)
    {a ℓ a' ℓ' : ℕ → ℝ} (h : P.IsPath a ℓ) (h' : P.IsPath a' ℓ') (hA : a 0 < a' 0) :
    Tendsto (fun t => exp (P.x a ℓ t)) atTop (𝓝 P.ybar) ∧
      Tendsto (fun t => exp (P.x a' ℓ' t)) atTop (𝓝 P.ybar) ∧
      Tendsto (fun t => ℓ' t - ℓ t) atTop (𝓝 ((a' 0 - a 0) / P.α)) ∧
      ∀ᶠ t in atTop, ℓ t < ℓ' t :=
  P.better_technology hg0 h h' hA

theorem frozen_malthus37_pop_growth_rate (P : Econ.Malthus.Params) {a ℓ : ℕ → ℝ}
    (h : P.IsPath a ℓ) : Tendsto (fun t => ℓ (t + 1) - ℓ t) atTop (𝓝 (P.g / P.α)) :=
  P.pop_growth_rate h

theorem frozen_kremer37_growth_rate (P : Econ.Kremer.Params) {R T : ℝ} {A : ℝ → ℝ}
    (hR : 0 < R) (h : P.IsPath R T A) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun s => log (P.pop R (A s))) (P.g / P.α * P.pop R (A t)) t :=
  P.growth_rate hR h ht

theorem frozen_kremer37_finite_time (P : Econ.Kremer.Params) {R T : ℝ} {A : ℝ → ℝ}
    (hR : 0 < R) (h : P.IsPath R T A) (hT : 0 < T) : T ≤ P.Tstar (P.pop R (A 0)) :=
  P.finite_time hR h hT

theorem frozen_kremer37_exists_path (P : Econ.Kremer.Params) {R A0 : ℝ} (hR : 0 < R)
    (hA0 : 0 < A0) :
    P.IsPath R (P.Tstar (P.pop R A0)) (P.path R A0) ∧ P.path R A0 0 = A0 :=
  P.exists_path hR hA0

theorem frozen_kremer37_tendsto_atTop (P : Econ.Kremer.Params) {R : ℝ} {A : ℝ → ℝ}
    (hR : 0 < R) (h : P.IsPath R (P.Tstar (P.pop R (A 0))) A) (hA0 : 0 < A 0) :
    Tendsto (fun t => P.pop R (A t)) (𝓝[<] (P.Tstar (P.pop R (A 0)))) atTop :=
  P.tendsto_atTop hR h hA0

theorem frozen_kremer37_larger_region (P : Econ.Kremer.Params) {R R' T : ℝ} {A A' : ℝ → ℝ}
    (hR : 0 < R) (hRR : R < R') (h : P.IsPath R T A) (h' : P.IsPath R' T A')
    (h0 : A 0 = A' 0) {t : ℝ} (ht : t ∈ Ico 0 T) :
    P.pop R (A t) < P.pop R' (A' t) ∧
      HasDerivAt (fun s => log (A s)) (P.g * P.pop R (A t)) t ∧
      HasDerivAt (fun s => log (A' s)) (P.g * P.pop R' (A' t)) t ∧
      P.g * P.pop R (A t) < P.g * P.pop R' (A' t) ∧
      (0 < t → A t < A' t) :=
  P.larger_region hR hRR h h' h0 ht

end Econ.Audit
