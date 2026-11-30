/-
# Frozen statements: the equilibrium set of a supermodular game is a complete lattice

Headline statements of `Games/NashLattice`, copied after the adversarial review recorded in
`Audit/REVIEW-batch32.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.NashLattice

@[expose] public section

namespace Econ.Audit

open Function Econ

set_option linter.unusedSectionVars false

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

theorem frozen_isBestResponse_max {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u)
    {i : I} {y y' : ∀ j, S j} (hy : ∀ j, j ≠ i → y j ≤ y' j) {t t' : S i}
    (ht : IsBestResponse u i y t) (ht' : IsBestResponse u i y' t') :
    IsBestResponse u i y' (max t t') :=
  isBestResponse_max hu hy ht ht'

theorem frozen_isBestResponse_min {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u)
    {i : I} {y y' : ∀ j, S j} (hy : ∀ j, j ≠ i → y j ≤ y' j) {t t' : S i}
    (ht : IsBestResponse u i y t) (ht' : IsBestResponse u i y' t') :
    IsBestResponse u i y (min t t') :=
  isBestResponse_min hu hy ht ht'

theorem frozen_exists_least_nash_above [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) {x : ∀ j, S j} (hx : ∀ i, x i ≤ greatestBR u i x) :
    ∃ s, IsNash u s ∧ x ≤ s ∧ ∀ s', IsNash u s' → x ≤ s' → s ≤ s' :=
  exists_least_nash_above hu hx

theorem frozen_nash_isLeast_upperBounds [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ s, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} s :=
  nash_isLeast_upperBounds hu E hE

theorem frozen_nash_isGreatest_lowerBounds [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ s, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} s :=
  nash_isGreatest_lowerBounds hu E hE

theorem frozen_nashCompleteLattice_le_iff [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (s t : {s // IsNash u s}) :
    (nashCompleteLattice hu).le s t ↔ s.1 ≤ t.1 :=
  nashCompleteLattice_le_iff hu s t

theorem frozen_nashCompleteLattice_sSup_isLeast [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set {s // IsNash u s}) :
    IsLeast {s | IsNash u s ∧ s ∈ upperBounds (Subtype.val '' E)}
      ((nashCompleteLattice hu).sSup E).1 :=
  nashCompleteLattice_sSup_isLeast hu E

theorem frozen_nashCompleteLattice_sInf_isGreatest [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set {s // IsNash u s}) :
    IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds (Subtype.val '' E)}
      ((nashCompleteLattice hu).sInf E).1 :=
  nashCompleteLattice_sInf_isGreatest hu E

theorem frozen_isNash_sup_inf_of_twoPlayers (hI : AtMostTwoPlayers I)
    {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u) {s s' : ∀ j, S j}
    (hs : IsNash u s) (hs' : IsNash u s') :
    IsNash u (s ⊔ s') ∧ IsNash u (s ⊓ s') :=
  isNash_sup_inf_of_twoPlayers hI hu hs hs'

theorem frozen_zhouGame_sup_not_nash :
    HasStrategicComplements zhouGame ∧
      IsNash zhouGame ![0, 1, 0] ∧ IsNash zhouGame ![1, 0, 0] ∧
      (![0, 1, 0] ⊔ ![1, 0, 0] : Fin 3 → Fin 2) = ![1, 1, 0] ∧ ¬ IsNash zhouGame ![1, 1, 0] :=
  ⟨zhouGame_complements, zhouGame_sup_not_nash⟩

theorem frozen_zhouGame_nashCompleteLattice_sup :
    ((nashCompleteLattice zhouGame_complements).sup ⟨![0, 1, 0], zhouGame_isNash_010⟩
      ⟨![1, 0, 0], zhouGame_isNash_100⟩).1 = ![1, 1, 1] :=
  zhouGame_nashCompleteLattice_sup

end Econ.Audit
