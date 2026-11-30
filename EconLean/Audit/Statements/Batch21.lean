/-
# Frozen statements: dominance solvability in supermodular games

Headline statements of `Games/SupermodularISD`, copied after the adversarial review recorded in
`Audit/REVIEW-batch21.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.SupermodularISD

@[expose] public section

namespace Econ.Audit

open Function Econ

theorem frozen_isd_extremal_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) :
    ∃ n, ∀ slow shigh : ∀ j, S j,
      (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) →
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) →
      ∀ i, IsLeast (isd u n i) (slow i) ∧ IsGreatest (isd u n i) (shigh i) :=
  isd_extremal_nash hu

theorem frozen_isd_eq_singleton_of_unique_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) : ∃ n, ∀ i, isd u n i = {s i} :=
  isd_eq_singleton_of_unique_nash hu hs huniq

theorem frozen_bestResponse_mem_isd {I : Type*} [DecidableEq I] {S : I → Type*}
    {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j} {n : ℕ} (hs : ∀ j, s j ∈ isd u n j) {i : I}
    {b : S i} (hb : IsBestResponse u i s b) : b ∈ isd u (n + 1) i :=
  bestResponse_mem_isd hs hb

end Econ.Audit
