/-
# Frozen statements: adaptive learning in supermodular games

Headline statements of `Games/AdaptiveLearning`, copied after the adversarial review recorded in
`Audit/REVIEW-batch26.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.AdaptiveLearning

@[expose] public section

set_option linter.unusedSectionVars false

namespace Econ.Audit

open Finset Econ Function

section

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

theorem frozen_undominatedAgainst_def (u : I → (∀ j, S j) → ℝ) (X : Set (∀ j, S j)) (i : I)
    (t : S i) :
    UndominatedAgainst u X i t ↔ ¬ ∃ t' : S i, ∀ s ∈ X, u i (update s i t) < u i (update s i t') :=
  Iff.rfl

theorem frozen_isAdaptiveHull_def (u : I → (∀ j, S j) → ℝ) (x : ℕ → ∀ j, S j) :
    IsAdaptiveHull u x ↔ ∀ T, ∃ T', ∀ t, T' ≤ t → ∀ i,
      UndominatedAgainst u
        {y | ∀ j, (∃ a ∈ {y | ∃ r, T ≤ r ∧ r < t ∧ x r = y}, a j ≤ y j) ∧
          ∃ b ∈ {y | ∃ r, T ≤ r ∧ r < t ∧ x r = y}, y j ≤ b j} i (x t i) :=
  Iff.rfl

theorem frozen_isAdaptive_isAdaptiveHull {u : I → (∀ j, S j) → ℝ} {x : ℕ → ∀ j, S j}
    (hx : IsAdaptive u x) : IsAdaptiveHull u x :=
  hx.isAdaptiveHull

theorem frozen_isAdaptive_of_cournot {u : I → (∀ j, S j) → ℝ} {x : ℕ → ∀ j, S j}
    (h : ∀ t i, IsBestResponse u i (x t) (x (t + 1) i)) : IsAdaptive u x :=
  isAdaptive_of_cournot h

theorem frozen_exists_adaptive_between_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) :
    ∃ slow shigh : ∀ j, S j, (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) ∧
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) ∧
      ∃ T, ∀ t, T ≤ t → slow ≤ x t ∧ x t ≤ shigh :=
  exists_adaptive_between_extremal_nash hu hx

theorem frozen_adaptive_eventually_eq_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) :
    ∃ T, ∀ t, T ≤ t → x t = s :=
  adaptive_eventually_eq_of_unique_nash hu hs huniq hx

theorem frozen_greatestCournot_isAdaptive (u : I → (∀ j, S j) → ℝ) (x₀ : ∀ j, S j) :
    IsAdaptive u (greatestCournot u x₀) :=
  greatestCournot_isAdaptive u x₀

end

theorem frozen_quadBRDynamics_eventually_eq (x₀ : Bool → Fin 4) :
    ∃ T, ∀ t, T ≤ t → quadBRDynamics x₀ t = fun _ => 2 :=
  quadBRDynamics_eventually_eq x₀

theorem frozen_coordCycle_isAdaptive :
    IsAdaptive (S := fun _ : Bool => Bool) coordGame coordCycle :=
  coordCycle_isAdaptive

theorem frozen_coordCycle_not_eventually_const :
    ¬ ∃ (T : ℕ) (s : Bool → Bool), ∀ t, T ≤ t → coordCycle t = s :=
  coordCycle_not_eventually_const

end Econ.Audit
