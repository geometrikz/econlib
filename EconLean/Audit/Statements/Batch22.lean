/-
# Frozen statements: rationalizability and mixed dominance in supermodular games

Headline statements of `Games/SupermodularRationalizable`, copied after the adversarial review
recorded in `Audit/REVIEW-batch22.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a
new review.
-/
module

public import EconLean.Games.SupermodularRationalizable

@[expose] public section

namespace Econ.Audit

open Function Econ

theorem frozen_isdMixed_extremal_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) :
    ∃ n, ∀ slow shigh : ∀ j, S j,
      (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) →
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) →
      ∀ i, IsLeast (isdMixed u n i) (slow i) ∧ IsGreatest (isdMixed u n i) (shigh i) :=
  isdMixed_extremal_nash hu

theorem frozen_rationalizable_extremal_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) {slow shigh : ∀ j, S j}
    (hlow : IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s)
    (hhigh : IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) (i : I) :
    IsLeast {t | Rationalizable u i t} (slow i) ∧
      IsGreatest {t | Rationalizable u i t} (shigh i) :=
  rationalizable_extremal_nash hu hlow hhigh i

theorem frozen_rationalizable_iff_of_unique_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) (i : I) {t : S i} :
    Rationalizable u i t ↔ t = s i :=
  rationalizable_iff_of_unique_nash hu hs huniq i

end Econ.Audit
