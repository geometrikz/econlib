/-
# Frozen statements: sequential best-response dynamics under ordinal complements

Headline statements of `Games/SequentialBROrdinal`, copied after the adversarial review recorded
in `Audit/REVIEW-batch35.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.SequentialBROrdinal

@[expose] public section

namespace Econ.Audit

open Function Finset Econ

set_option linter.unusedSectionVars false

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

theorem frozen_seqLeastBR_eventually_least_nash_ord [Fintype I] {u : I → (∀ j, S j) → ℝ}
    {σ : ℕ → I} {x₀ : ∀ j, S j} (hu : HasOrdinalComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) :
    ∃ s N, IsNash u s ∧ x₀ ≤ s ∧ (∀ s', IsNash u s' → x₀ ≤ s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ x₀ n = s :=
  seqLeastBR_eventually_least_nash_ord hu hσ hx₀

theorem frozen_seqGreatestBR_eventually_greatest_nash_ord [Fintype I] {u : I → (∀ j, S j) → ℝ}
    {σ : ℕ → I} {x₀ : ∀ j, S j} (hu : HasOrdinalComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) :
    ∃ s N, IsNash u s ∧ s ≤ x₀ ∧ (∀ s', IsNash u s' → s' ≤ x₀ → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ x₀ n = s :=
  seqGreatestBR_eventually_greatest_nash_ord hu hσ hx₀

theorem frozen_scGame_seqLeastBR :
    HasOrdinalComplements (S := fun _ : Bool => Fin 3) scGame ∧
    ¬ HasStrategicComplements (S := fun _ : Bool => Fin 3) scGame ∧
    IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 1) ∧
    IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 2) ∧
    ∃ N, ∀ n, N ≤ n → seqLeastBR (S := fun _ : Bool => Fin 3) scGame alternate
      (fun _ => (univ : Finset (Fin 3)).min' univ_nonempty) n = fun _ => 1 :=
  scGame_seqLeastBR

theorem frozen_scTable : scTable = ![![0, 0, 0], ![2, 2, 1], ![1, 1, 2]] := rfl

end Econ.Audit
