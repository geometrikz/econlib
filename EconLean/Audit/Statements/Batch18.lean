/-
# Frozen statements: rural hospitals for matching with contracts, one-shot deviation principle

Headline statements of `Matching/ContractsRural` and `Games/OneShotDeviation`, copied after the
adversarial review recorded in `Audit/REVIEW-batch18.md`. Each is closed by the library theorem,
so if a library statement is ever weakened this file stops compiling. Do not edit a statement
here without a new review.
-/
module

public import EconLean.Matching.ContractsRural
public import EconLean.Games.OneShotDeviation

@[expose] public section

namespace Econ.Audit

open Set Function Econ

theorem frozen_doctor_optimal_hospital_pessimal {X : Type*} {cD cH : ChoiceFn X}
    (hsD : cD.Substitutes) (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC) :
    ∃ Ystar, IsStableAlloc cD cH Ystar ∧
      ∀ Y, IsStableAlloc cD cH Y → cD.C (Ystar ∪ Y) = Ystar ∧ cH.C (Ystar ∪ Y) = Y :=
  doctor_optimal_hospital_pessimal hsD hsH hiD hiH

theorem frozen_hospital_optimal_doctor_pessimal {X : Type*} {cD cH : ChoiceFn X}
    (hsD : cD.Substitutes) (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC) :
    ∃ Ystar, IsStableAlloc cD cH Ystar ∧
      ∀ Y, IsStableAlloc cD cH Y → cH.C (Ystar ∪ Y) = Ystar ∧ cD.C (Ystar ∪ Y) = Y :=
  hospital_optimal_doctor_pessimal hsD hsH hiD hiH

theorem frozen_stable_ncard_eq {X : Type*} [Finite X] {cD cH : ChoiceFn X}
    (hsD : cD.Substitutes) (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC)
    (hlD : cD.LAD) (hlH : cH.LAD) {Y Y' : Set X}
    (hY : IsStableAlloc cD cH Y) (hY' : IsStableAlloc cD cH Y') : Y.ncard = Y'.ncard :=
  stable_ncard_eq hsD hsH hiD hiH hlD hlH hY hY'

theorem frozen_discPayoff_oneShot {I : Type*} [DecidableEq I] {S : I → Type*}
    {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (σ : RepeatedProfile S) (h : List (∀ j, S j)) (i : I) (s : S i) :
    discPayoff u δ (update σ i (oneShot σ i h s)) h i =
      (1 - δ) * u i (update (fun j => σ j h) i s) +
        δ * discPayoff u δ σ (update (fun j => σ j h) i s :: h) i :=
  discPayoff_oneShot hδ0 hδ1 hM σ h i s

theorem frozen_isRepeatedSPE_iff_oneShot {I : Type*} [DecidableEq I] {S : I → Type*}
    {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (σ : RepeatedProfile S) :
    IsRepeatedSPE u δ σ ↔ ∀ (h : List (∀ j, S j)) (i : I) (s : S i),
      (1 - δ) * u i (update (fun j => σ j h) i s) +
        δ * discPayoff u δ σ (update (fun j => σ j h) i s :: h) i ≤ discPayoff u δ σ h i :=
  isRepeatedSPE_iff_oneShot hδ0 hδ1 hM σ

end Econ.Audit
