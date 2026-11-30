/-
# Frozen statements: discrete-time mean field games, Lasry–Lions uniqueness

Headline statements of `Macro/MFG/LasryLions.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-lasry-lions.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.LasryLions

@[expose] public section

namespace Econ.Audit

open Econ Finset MFG MFG.Game

namespace LasryLionsFrozen

variable {X : Type*} [Fintype X] (g : Game X)

theorem frozen_ll_flow_isDist {β : Policy X} (hβ : β.Admissible) (t : ℕ) :
    IsDist (g.flow β t) :=
  g.flow_isDist hβ t

theorem frozen_ll_sum_nonpos {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') :
    ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) ≤ 0 :=
  g.lasryLions_sum_nonpos h h'

theorem frozen_ll_unique {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : Monotone' g.G) :
    ∀ t < g.T, m t = m' t :=
  g.lasryLions h h' hF hG

theorem frozen_ll_terminal {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, Monotone' (g.F t)) (hG : StrictMonotone' g.G) :
    m g.T = m' g.T :=
  g.lasryLions_terminal h h' hF hG

theorem frozen_ll_common_path {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, StrictMonotone' (g.F t))
    (hG : StrictMonotone' g.G) :
    (∀ t ≤ g.T, m t = m' t) ∧ ∀ γ : Policy X, γ.Admissible → g.cost α' m ≤ g.cost γ m :=
  g.lasryLions_common_path h h' hF hG

theorem frozen_ll_example₁ :
    example₁.IsEquilibrium stay (fun _ _ => 1 / 2) ∧ ∀ t, Game.StrictMonotone' (example₁.F t) :=
  example₁_equilibrium

end LasryLionsFrozen

end Econ.Audit
