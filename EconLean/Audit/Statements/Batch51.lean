/-
# Frozen statements: supermodular games on chains with upper semicontinuous payoffs

Headline statements of `Games/NashZhouUSC`, copied after the adversarial review recorded in
`Audit/REVIEW-batch51.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.NashZhouUSC

@[expose] public section

namespace Econ.Audit

open Econ

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLinearOrder (S i)]
  [∀ i, TopologicalSpace (S i)] [∀ i, OrderTopology (S i)]

theorem frozen_b51_hasSubcompleteBR_of_usc {u : I → (∀ j, S j) → ℝ}
    (hu : ∀ i s, UpperSemicontinuous fun a => ownPayoff u i a s) : HasSubcompleteBR u :=
  hasSubcompleteBR_of_usc hu

theorem frozen_b51_nash_complete_of_usc {u : I → (∀ j, S j) → ℝ}
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hu : ∀ i s, UpperSemicontinuous fun a => ownPayoff u i a s) :
    (∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x) ∧
      (∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y) ∧
      ∀ E : Set (∀ j, S j), (∀ e ∈ E, IsNash u e) →
        (∃ z, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} z) ∧
          ∃ z, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} z :=
  nash_complete_of_usc hs hu

theorem frozen_b51_usc_witness :
    (∀ i, SingleCrossingOn (ownPayoff compGame i)) ∧
      ∀ i s, UpperSemicontinuous fun a => ownPayoff compGame i a s :=
  usc_witness

theorem frozen_b51_compGame_isNash_iff (s : Fin 2 → Set.Icc (0 : ℝ) 1) :
    IsNash compGame s ↔ (s 0 : ℝ) = s 1 :=
  compGame_isNash_iff s

theorem frozen_b51_no_bestResponse_witness :
    ¬ HasSubcompleteBR jumpGame :=
  no_bestResponse_witness

theorem frozen_b51_jumpGame_no_nash (s : Fin 1 → Set.Icc (0 : ℝ) 1) : ¬ IsNash jumpGame s :=
  jumpGame_no_nash s

theorem frozen_b51_jumpGame_not_usc :
    ¬ ∀ i s, UpperSemicontinuous fun a => ownPayoff jumpGame i a s :=
  jumpGame_not_usc

end Econ.Audit
