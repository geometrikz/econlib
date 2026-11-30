/-
# Frozen statements: three players, correlated vs independent rationalizability

Headline statements of `Games/RationalizableThreePlayer`, copied after the adversarial review
recorded in `Audit/REVIEW-batch25.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Games.RationalizableThreePlayer

@[expose] public section

namespace Econ.Audit

open Finset Econ

/-- Player `2`'s payoffs in the witness are the intended four matrices. -/
theorem frozen_threeV_def (x a b : Fin 4) :
    threeV x a b =
      if x = 0 then 8 * (isZero a * isZero b)
      else if x = 1 then 4 * (isZero a * isZero b) + 4 * ((1 - isZero a) * (1 - isZero b))
      else if x = 2 then 8 * ((1 - isZero a) * (1 - isZero b))
      else 3 :=
  rfl

theorem frozen_threeGame_def (i : Fin 3) (s : Fin 3 → Fin 4) :
    threeGame i s = if i = 2 then threeV (s 2) (s 0) (s 1) else 0 :=
  rfl

theorem frozen_threeGame_B_not_bestResponse {σ : Fin 3 → Fin 4 → ℝ} (hσ : IsMixedProfile σ) :
    ¬ IsBestResponseTo threeGame σ 2 1 :=
  threeGame_B_not_bestResponse hσ

theorem frozen_threeGame_B_corrRationalizable : CorrRationalizable threeGame 2 1 :=
  threeGame_B_corrRationalizable

theorem frozen_threeGame_B_not_rationalizable : ¬ Rationalizable threeGame 2 1 :=
  threeGame_B_not_rationalizable

theorem frozen_exists_corrRationalizable_not_rationalizable :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, CorrRationalizable u 2 1 ∧ ¬ Rationalizable u 2 1 :=
  exists_corrRationalizable_not_rationalizable

theorem frozen_exists_isdMixed_not_rationalizable :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ,
      (∀ n, (1 : Fin 4) ∈ isdMixed u n 2) ∧ ¬ Rationalizable u 2 1 :=
  exists_isdMixed_not_rationalizable

theorem frozen_not_atMostTwoPlayers_fin_three : ¬ AtMostTwoPlayers (Fin 3) :=
  not_atMostTwoPlayers_fin_three

end Econ.Audit
