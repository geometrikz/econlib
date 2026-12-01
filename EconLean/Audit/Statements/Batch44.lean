/-
# Frozen statements: Zhou's theorem on complete lattices

Headline statements of `Games/NashZhou`, copied after the adversarial review recorded in
`Audit/REVIEW-batch44.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.NashZhou

@[expose] public section

namespace Econ.Audit

open Econ

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLattice (S i)]

theorem frozen_b44_nash_isLeast_upperBounds_complete {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hsc : HasSubcompleteBR u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} z :=
  nash_isLeast_upperBounds_complete hq hs hsc E hE

theorem frozen_b44_nash_isGreatest_lowerBounds_complete {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hsc : HasSubcompleteBR u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} z :=
  nash_isGreatest_lowerBounds_complete hq hs hsc E hE

theorem frozen_b44_hasSubcompleteBR_of_finite [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) : HasSubcompleteBR u :=
  hasSubcompleteBR_of_finite hq

end Econ.Audit
