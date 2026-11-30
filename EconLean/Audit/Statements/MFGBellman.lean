/-
# Frozen statements: Bellman-optimal mean field equilibria

Headline statements of `Macro/MFG/Bellman.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-bellman.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.Bellman

@[expose] public section

namespace Econ.Audit

open Finset Set Econ.MFG Econ.MFG.Game

theorem frozen_mfgb_J_of_lt {X : Type*} [Fintype X] (g : Game X) (β : Policy X)
    (m : ℕ → X → ℝ) {t : ℕ} (ht : t < g.T) (x : X) :
    g.J β m t x = g.F t (m t) x + g.L t x (β t x) + ∑ y, β t x y * g.J β m (t + 1) y :=
  g.J_of_lt β m ht x

theorem frozen_mfgb_J_of_ge {X : Type*} [Fintype X] (g : Game X) (β : Policy X)
    (m : ℕ → X → ℝ) {t : ℕ} (ht : g.T ≤ t) (x : X) : g.J β m t x = g.G (m g.T) x :=
  g.J_of_ge β m ht x

theorem frozen_mfgb_V_of_lt {X : Type*} [Fintype X] (g : Game X) (m : ℕ → X → ℝ) {t : ℕ}
    (ht : t < g.T) (x : X) :
    g.V m t x = sInf (g.bellObj m t x (g.V m (t + 1)) '' g.distSet) :=
  g.V_of_lt m ht x

theorem frozen_mfgb_V_of_ge {X : Type*} [Fintype X] (g : Game X) (m : ℕ → X → ℝ) {t : ℕ}
    (ht : g.T ≤ t) (x : X) : g.V m t x = g.G (m g.T) x :=
  g.V_of_ge m ht x

theorem frozen_mfgb_isBellmanOptimal_iff {X : Type*} [Fintype X] (g : Game X) (α : Policy X)
    (m : ℕ → X → ℝ) :
    g.IsBellmanOptimal α m ↔
      α.Admissible ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible → g.J α m t x ≤ g.J β m t x :=
  g.isBellmanOptimal_iff α m

theorem frozen_mfgb_V_le_J {X : Type*} [Fintype X] {g : Game X} [Nonempty X]
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) {β : Policy X} (hβ : β.Admissible) (t : ℕ) (x : X) :
    g.V m t x ≤ g.J β m t x :=
  V_le_J hLc m hβ t x

theorem frozen_mfgb_exists_isBellmanOptimal {X : Type*} [Fintype X] {g : Game X} [Nonempty X]
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet) (m : ℕ → X → ℝ) :
    ∃ α : Policy X, g.IsBellmanOptimal α m :=
  exists_isBellmanOptimal hLc m

theorem frozen_mfgb_cost_eq_sum_J {X : Type*} [Fintype X] {g : Game X} (β : Policy X)
    (m : ℕ → X → ℝ) : g.cost β m = ∑ x, g.m₀ x * g.J β m 0 x :=
  cost_eq_sum_J β m

theorem frozen_mfgb_exists_bellmanOptimal {X : Type*} [Fintype X] {g : Game X} [Nonempty X]
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet) (m : ℕ → X → ℝ) :
    ∃ α : Policy X, α.Admissible ∧ ∀ t ≤ g.T, ∀ x, g.J α m t x = g.V m t x :=
  exists_bellmanOptimal hLc m

theorem frozen_mfgb_flow_mul_gap_eq_zero {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m) {t : ℕ} (ht : t < g.T) (x : X) :
    g.flow α t x * g.gap α m t x = 0 :=
  flow_mul_gap_eq_zero hLc h ht x

theorem frozen_mfgb_refine_equilibrium {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m) :
    ∃ α' : Policy X, g.IsEquilibrium α' m ∧ g.IsBellmanOptimal α' m ∧
      ∀ t x, g.flow α t x ≠ 0 → α' t x = α t x :=
  refine_equilibrium hLc h

theorem frozen_mfgb_exists_bellman_equilibrium {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ∃ α m, g.IsEquilibrium α m ∧ g.IsBellmanOptimal α m :=
  exists_bellman_equilibrium hLc hLconv hF hG

theorem frozen_mfgb_bellObj_eq {X : Type*} [Fintype X] (g : Game X) (m : ℕ → X → ℝ) (t : ℕ)
    (x : X) (W p : X → ℝ) :
    g.bellObj m t x W p = g.F t (m t) x + g.L t x p + ∑ y, p y * W y :=
  rfl

theorem frozen_mfgb_gap_eq {X : Type*} [Fintype X] (g : Game X) (β : Policy X)
    (m : ℕ → X → ℝ) (t : ℕ) (x : X) :
    g.gap β m t x = g.bellObj m t x (g.V m (t + 1)) (β t x) - g.V m t x :=
  rfl

end Econ.Audit
