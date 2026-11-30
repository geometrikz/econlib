/-
# Frozen statements: correlated minmax values

Headline statements of `Games/CorrelatedMinmax`, copied after the adversarial review recorded in
`Audit/REVIEW-batch28.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.CorrelatedMinmax

@[expose] public section

set_option linter.unusedSectionVars false

namespace Econ.Audit

open Finset Econ Function

section

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

theorem frozen_corrMinmax_def (u : I → (∀ j, S j) → ℝ) (i : I) :
    corrMinmax u i = sInf ((fun μ => univ.sup' univ_nonempty fun t : S i =>
      ∑ s, μ s * u i (update s i t)) '' lotteries (∀ j, S j)) :=
  rfl

theorem frozen_exists_corrMinmax_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ μ ∈ lotteries (∀ j, S j), bestCorrDev u μ i = corrMinmax u i ∧
      ∀ ν ∈ lotteries (∀ j, S j), corrMinmax u i ≤ bestCorrDev u ν i :=
  exists_corrMinmax_attained u i

theorem frozen_corrMinmax_le_mixedMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    corrMinmax u i ≤ mixedMinmax u i :=
  corrMinmax_le_mixedMinmax u i

theorem frozen_corrMinmax_eq_mixedMinmax_of_twoPlayers (hI : AtMostTwoPlayers I)
    (u : I → (∀ j, S j) → ℝ) (i : I) : corrMinmax u i = mixedMinmax u i :=
  corrMinmax_eq_mixedMinmax_of_twoPlayers hI u i

end

theorem frozen_punishV_def (x a b : Fin 4) :
    punishV x a b =
      if x = 0 then isZero a * (1 - isZero b)
      else if x = 1 then (1 - isZero a) * isZero b
      else if x = 2 then isZero a * isZero b - (1 - isZero a) * (1 - isZero b)
      else (1 - isZero a) * (1 - isZero b) - isZero a * isZero b :=
  rfl

theorem frozen_punishGame_corrMinmax : corrMinmax punishGame 2 = 0 :=
  punishGame_corrMinmax

theorem frozen_punishGame_mixedMinmax_pos : 0 < mixedMinmax punishGame 2 :=
  punishGame_mixedMinmax_pos

theorem frozen_exists_corrMinmax_lt_mixedMinmax :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, corrMinmax u 2 < mixedMinmax u 2 :=
  exists_corrMinmax_lt_mixedMinmax

end Econ.Audit
