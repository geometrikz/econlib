/-
# Frozen statements: mixed-strategy minmax values

Headline statements of `Games/MixedMinmax`, copied after the adversarial review recorded in
`Audit/REVIEW-batch27.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.MixedMinmax

@[expose] public section

set_option linter.unusedSectionVars false

namespace Econ.Audit

open Finset Econ Function

section

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

theorem frozen_mixedMinmax_def (u : I → (∀ j, S j) → ℝ) (i : I) :
    mixedMinmax u i = sInf ((fun σ => univ.sup' univ_nonempty fun t : S i => pureDev u σ i t) ''
      {σ | IsMixedProfile σ}) :=
  rfl

theorem frozen_exists_mixedMinmax_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ σ, IsMixedProfile σ ∧ bestPureDev u σ i = mixedMinmax u i ∧
      ∀ τ, IsMixedProfile τ → mixedMinmax u i ≤ bestPureDev u τ i :=
  exists_mixedMinmax_attained u i

theorem frozen_isGreatest_bestPureDev (u : I → (∀ j, S j) → ℝ) (σ : ∀ i, S i → ℝ) (i : I) :
    IsGreatest ((fun τ => mixedPayoff u (update σ i τ) i) '' lotteries (S i))
      (bestPureDev u σ i) :=
  isGreatest_bestPureDev u σ i

theorem frozen_mixedMinmax_le_pureMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    mixedMinmax u i ≤ pureMinmax u i :=
  mixedMinmax_le_pureMinmax u i

theorem frozen_mixedMinmax_le_of_isMixedNash {u : I → (∀ j, S j) → ℝ} {σ : ∀ i, S i → ℝ}
    (h : IsMixedNash u σ) (i : I) : mixedMinmax u i ≤ mixedPayoff u σ i :=
  mixedMinmax_le_of_isMixedNash h i

end

theorem frozen_pennies_mixedMinmax : mixedMinmax penniesPayoff true = 0 :=
  pennies_mixedMinmax

theorem frozen_pennies_pureMinmax : pureMinmax penniesPayoff true = 1 :=
  pennies_pureMinmax

theorem frozen_exists_strictlyIR_mixed_not_pure :
    ∃ (u : Bool → (Bool → Bool) → ℝ) (a : Bool → Bool),
      (∀ i, mixedMinmax u i < u i a) ∧ ¬ ∀ i, pureMinmax u i < u i a :=
  exists_strictlyIR_mixed_not_pure

end Econ.Audit
