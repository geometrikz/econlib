/-
# Frozen statements: MFG existence under weakened continuity

Headline statements of `Macro/MFG/ExistenceWeak.lean`, copied verbatim after
the context-isolated adversarial review (record in
`Audit/REVIEW-mfg-existence-weak.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.ExistenceWeak

@[expose] public section

namespace Econ.Audit

open Finset Set Econ.MFG Econ.MFG.Game

theorem frozen_mfgw_exists_equilibrium_of_simplex {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsEquilibrium α m :=
  exists_equilibrium_of_simplex hLc hLconv hF hG

theorem frozen_mfgw_exists_bellman_equilibrium_of_simplex {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsEquilibrium α m ∧ g.IsBellmanOptimal α m :=
  exists_bellman_equilibrium_of_simplex hLc hLconv hF hG

theorem frozen_mfgw_exists_unique_path_of_simplex {X : Type*} [Fintype X] {g : Game X}
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsEquilibrium α m ∧
      ∀ α' m', g.IsEquilibrium α' m' → ∀ t ≤ g.T, m' t = m t :=
  exists_unique_path_of_simplex hLc hLconv hF hG hFm hGm

theorem frozen_mfgw_distSet_eq {X : Type*} [Fintype X] (g : Game X) :
    g.distSet = {p | IsDist p} :=
  rfl

end Econ.Audit
