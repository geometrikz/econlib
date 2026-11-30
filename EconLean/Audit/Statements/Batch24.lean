/-
# Frozen statements: rationalizability in two-player games

Headline statements of `Games/RationalizableTwoPlayer`, copied after the adversarial review
recorded in `Audit/REVIEW-batch24.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Games.RationalizableTwoPlayer

@[expose] public section

namespace Econ.Audit

open Finset Econ

/-- The hypothesis is the intended one: any two opponents of a player coincide. -/
theorem frozen_atMostTwoPlayers_def (I : Type*) :
    AtMostTwoPlayers I ↔ ∀ i j k : I, j ≠ i → k ≠ i → j = k :=
  Iff.rfl

theorem frozen_isBRSet_of_twoPlayers {I : Type*} [Fintype I] [DecidableEq I]
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (hI : AtMostTwoPlayers I)
    {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)} (hR : IsCorrBRSet u R) : IsBRSet u R :=
  hR.isBRSet_of_twoPlayers hI

theorem frozen_rationalizable_iff_corr_of_twoPlayers {I : Type*} [Fintype I] [DecidableEq I]
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (hI : AtMostTwoPlayers I)
    {u : I → (∀ j, S j) → ℝ} {i : I} {t : S i} :
    Rationalizable u i t ↔ CorrRationalizable u i t :=
  rationalizable_iff_corr_of_twoPlayers hI

theorem frozen_rationalizable_iff_isdMixed_of_twoPlayers {I : Type*} [Fintype I]
    [DecidableEq I] {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Nonempty (S i)] (hI : AtMostTwoPlayers I) (u : I → (∀ j, S j) → ℝ) :
    ∃ N, ∀ n, N ≤ n → ∀ i (t : S i), Rationalizable u i t ↔ t ∈ isdMixed u n i :=
  rationalizable_iff_isdMixed_of_twoPlayers hI u

theorem frozen_rationalizable_iff_forall_isdMixed_of_twoPlayers {I : Type*} [Fintype I]
    [DecidableEq I] {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Nonempty (S i)] (hI : AtMostTwoPlayers I) (u : I → (∀ j, S j) → ℝ) (i : I)
    (t : S i) : Rationalizable u i t ↔ ∀ n, t ∈ isdMixed u n i :=
  rationalizable_iff_forall_isdMixed_of_twoPlayers hI u i t

theorem frozen_pearceGame_C_not_rationalizable :
    ¬ Rationalizable (S := fun _ : Bool => Fin 3) pearceGame false 2 :=
  pearceGame_C_not_rationalizable

theorem frozen_pearceGame_A_rationalizable :
    Rationalizable (S := fun _ : Bool => Fin 3) pearceGame false 0 :=
  pearceGame_A_rationalizable

end Econ.Audit
