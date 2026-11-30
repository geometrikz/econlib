/-
# Frozen statements: maxmin values

Headline statements of `Games/Maxmin`, copied after the adversarial review recorded in
`Audit/REVIEW-batch29.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.Maxmin

@[expose] public section

set_option linter.unusedSectionVars false

namespace Econ.Audit

open Finset Econ Function

section

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

theorem frozen_maxmin_def (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i = sSup ((fun α : S i → ℝ => univ.inf' univ_nonempty fun s : ∀ j, S j =>
      ∑ t, α t * u i (update s i t)) '' lotteries (S i)) :=
  rfl

theorem frozen_exists_maxmin_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ α ∈ lotteries (S i), worstPayoff u i α = maxmin u i ∧
      ∀ β ∈ lotteries (S i), worstPayoff u i β ≤ maxmin u i :=
  exists_maxmin_attained u i

theorem frozen_maxmin_eq_corrMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i = corrMinmax u i :=
  maxmin_eq_corrMinmax u i

theorem frozen_maxmin_le_mixedMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i ≤ mixedMinmax u i :=
  maxmin_le_mixedMinmax u i

theorem frozen_maxmin_eq_mixedMinmax_of_twoPlayers (hI : AtMostTwoPlayers I)
    (u : I → (∀ j, S j) → ℝ) (i : I) : maxmin u i = mixedMinmax u i :=
  maxmin_eq_mixedMinmax_of_twoPlayers hI u i

theorem frozen_maxmin_le_of_isMixedNash {u : I → (∀ j, S j) → ℝ} {σ : ∀ i, S i → ℝ}
    (h : IsMixedNash u σ) (i : I) : maxmin u i ≤ mixedPayoff u σ i :=
  maxmin_le_of_isMixedNash h i

end

theorem frozen_exists_maxmin_lt_mixedMinmax :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, maxmin u 2 < mixedMinmax u 2 :=
  exists_maxmin_lt_mixedMinmax

end Econ.Audit
