/-
# Frozen statements: existence of a mean field equilibrium

Headline statements of `Macro/MFG/Existence.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-existence.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.Existence

@[expose] public section

namespace Econ.Audit

open Finset Set Filter Topology Econ.MFG Econ.MFG.Game

theorem frozen_mfgx_occOf_mem {X : Type*} [Fintype X] (g : Game X) {β : Policy X}
    (hβ : β.Admissible) : g.occOf β ∈ g.OccSet :=
  g.occOf_mem hβ

theorem frozen_mfgx_occOf_polOf {X : Type*} [Fintype X] (g : Game X) [DecidableEq X]
    {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) : g.occOf (g.polOf ρ) = ρ :=
  g.occOf_polOf hρ

theorem frozen_mfgx_liftCost_occOf {X : Type*} [Fintype X] (g : Game X) (β : Policy X)
    (m : ℕ → X → ℝ) : g.liftCost (g.occOf β) m = g.cost β m :=
  g.liftCost_occOf β m

theorem frozen_mfgx_isCompact_occSet {X : Type*} [Fintype X] (g : Game X) :
    IsCompact g.OccSet :=
  g.isCompact_occSet

theorem frozen_mfgx_convexOn_liftCost {X : Type*} [Fintype X] (g : Game X)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x)) (m : ℕ → X → ℝ) :
    ConvexOn ℝ g.OccSet fun ρ => g.liftCost ρ m :=
  g.convexOn_liftCost hLconv m

theorem frozen_mfgx_continuousOn_liftCost {X : Type*} [Fintype X] (g : Game X)
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ContinuousOn (fun p : g.Occ × g.Occ => g.liftCost p.2 (g.marg p.1))
      (g.OccSet ×ˢ g.OccSet) :=
  g.continuousOn_liftCost hLc hF hG

theorem frozen_mfgx_exists_equilibrium {X : Type*} [Fintype X] (g : Game X)
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ∃ α m, g.IsEquilibrium α m :=
  g.exists_equilibrium hLc hLconv hF hG

theorem frozen_mfgx_exists_unique_path {X : Type*} [Fintype X] (g : Game X)
    (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsEquilibrium α m ∧
      ∀ α' m', g.IsEquilibrium α' m' → ∀ t ≤ g.T, m' t = m t :=
  g.exists_unique_path hLc hLconv hF hG hFm hGm

end Econ.Audit
