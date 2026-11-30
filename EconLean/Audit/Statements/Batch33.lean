/-
# Frozen statements: sequential best-response dynamics in supermodular games

Headline statements of `Games/SequentialBR`, copied after the adversarial review recorded in
`Audit/REVIEW-batch33.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.SequentialBR

@[expose] public section

namespace Econ.Audit

open Function Finset Econ

set_option linter.unusedSectionVars false

theorem frozen_fair_def {I : Type*} (σ : ℕ → I) : Fair σ ↔ ∀ i N, ∃ n, N ≤ n ∧ σ n = i :=
  Iff.rfl

theorem frozen_fair_roundRobin (k : ℕ) [NeZero k] : Fair (roundRobin k) := fair_roundRobin k

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

theorem frozen_seqLeastBR_succ (u : I → (∀ j, S j) → ℝ) (σ : ℕ → I) (x₀ : ∀ j, S j) (n : ℕ) :
    seqLeastBR u σ x₀ (n + 1) =
      update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n)) :=
  rfl

theorem frozen_seqLeastBR_eventually_least_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    {σ : ℕ → I} {x₀ : ∀ j, S j} (hu : HasStrategicComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) :
    ∃ s N, IsNash u s ∧ x₀ ≤ s ∧ (∀ s', IsNash u s' → x₀ ≤ s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ x₀ n = s :=
  seqLeastBR_eventually_least_nash hu hσ hx₀

theorem frozen_seqGreatestBR_eventually_greatest_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    {σ : ℕ → I} {x₀ : ∀ j, S j} (hu : HasStrategicComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) :
    ∃ s N, IsNash u s ∧ s ≤ x₀ ∧ (∀ s', IsNash u s' → s' ≤ x₀ → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ x₀ n = s :=
  seqGreatestBR_eventually_greatest_nash hu hσ hx₀

theorem frozen_coordGame_contrast :
    (fun i => leastBR (S := fun _ : Bool => Bool) coordGame i id) = (fun b => !b) ∧
      (fun i => leastBR (S := fun _ : Bool => Bool) coordGame i (fun b => !b)) = id ∧
      Fair alternate ∧
      ∀ n, 1 ≤ n → seqLeastBR (S := fun _ : Bool => Bool) coordGame alternate id n =
        fun _ => true :=
  ⟨coordGame_simultaneous_cycle.1, coordGame_simultaneous_cycle.2, fair_alternate,
    coordGame_seqLeastBR⟩

end Econ.Audit
