/-
# Frozen statements: the rural hospitals theorem, agent by agent

Headline statements of `Matching/ContractsRuralAgent`, copied after the adversarial review
recorded in `Audit/REVIEW-batch30.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Matching.ContractsRuralAgent

@[expose] public section

namespace Econ.Audit

open Set Econ

theorem frozen_ladFor_def {X A : Type*} (c : ChoiceFn X) (owner : X → A) :
    c.LADFor owner ↔ ∀ a Y Z, Y ⊆ Z →
      (c.C Y ∩ {x | owner x = a}).ncard ≤ (c.C Z ∩ {x | owner x = a}).ncard :=
  Iff.rfl

theorem frozen_stable_ncard_fiber_eq {X D H : Type*} {cD cH : ChoiceFn X} [Fintype X]
    [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] {doctor : X → D} {hosp : X → H}
    (hsD : cD.Substitutes) (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC)
    (hlD : cD.LADFor doctor) (hlH : cH.LADFor hosp) {Y Y' : Set X}
    (hY : IsStableAlloc cD cH Y) (hY' : IsStableAlloc cD cH Y') :
    (∀ h, (Y ∩ {x | hosp x = h}).ncard = (Y' ∩ {x | hosp x = h}).ncard) ∧
      ∀ d, (Y ∩ {x | doctor x = d}).ncard = (Y' ∩ {x | doctor x = d}).ncard :=
  stable_ncard_fiber_eq hsD hsH hiD hiH hlD hlH hY hY'

theorem frozen_stable_employed_iff {X D H : Type*} {cD cH : ChoiceFn X} [Fintype X]
    [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] {doctor : X → D} {hosp : X → H}
    (hsD : cD.Substitutes) (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC)
    (hlD : cD.LADFor doctor) (hlH : cH.LADFor hosp) {Y Y' : Set X}
    (hY : IsStableAlloc cD cH Y) (hY' : IsStableAlloc cD cH Y') :
    (∀ h, (∃ x ∈ Y, hosp x = h) ↔ ∃ x ∈ Y', hosp x = h) ∧
      ∀ d, (∃ x ∈ Y, doctor x = d) ↔ ∃ x ∈ Y', doctor x = d :=
  stable_employed_iff hsD hsH hiD hiH hlD hlH hY hY'

theorem frozen_unitDemand_ladFor {X A : Type*} [Finite X] (owner : X → A) (rank : X → ℕ)
    (hrank : ∀ x y, owner x = owner y → rank x = rank y → x = y) :
    (ChoiceFn.unitDemand owner rank).LADFor owner :=
  ChoiceFn.unitDemand_ladFor owner rank hrank

theorem frozen_rhMarket_spec :
    let cD := ChoiceFn.unitDemand Prod.fst rhDoctorRank
    let cH := ChoiceFn.unitDemand Prod.snd rhHospRank
    cD.Substitutes ∧ cH.Substitutes ∧ cD.IRC ∧ cH.IRC ∧ cD.LADFor Prod.fst ∧
      cH.LADFor Prod.snd ∧ IsStableAlloc cD cH {x | x.1 = x.2} ∧
      IsStableAlloc cD cH {x | x.1 ≠ x.2} ∧ {x : Bool × Bool | x.1 = x.2} ≠ {x | x.1 ≠ x.2} :=
  rhMarket_spec

end Econ.Audit
