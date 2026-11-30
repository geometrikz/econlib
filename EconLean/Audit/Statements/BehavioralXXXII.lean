/-
# Frozen statements: behavioral round 32

Headline statements of `Information/PersuasionMessages.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-32.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Information.PersuasionMessages

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXII

section PersuasionMessages
open Econ.Persuasion Finset Filter Topology
variable {Ω : Type*} [Fintype Ω]

theorem frozen_finrank_beliefDir_le [Nonempty Ω] : Module.finrank ℝ (beliefDir Ω) ≤ Fintype.card Ω := by
  first
  | exact @Econ.Persuasion.finrank_beliefDir_le ..
  | (apply @Econ.Persuasion.finrank_beliefDir_le <;> assumption)

theorem frozen_exists_splitting_of_comb {v : (Ω → ℝ) → ℝ} {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω)
    {ι : Type*} [Fintype ι] (z : ι → (Ω → ℝ) × ℝ) (w : ι → ℝ)
    (hz : ∀ i, (z i).1 ∈ beliefs Ω ∧ (z i).2 = v (z i).1) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hfst : ∀ ω, ∑ i, w i * (z i).1 ω = μ₀ ω) {M : ℕ}
    (hM : Fintype.card ι ≤ M) :
    ∃ s : Splitting μ₀, s.K = M ∧ s.value v = ∑ i, w i * (z i).2 := by
  first
  | exact @Econ.Persuasion.exists_splitting_of_comb ..
  | (apply @Econ.Persuasion.exists_splitting_of_comb <;> assumption)

theorem frozen_exists_optimal_splitting_card {v : (Ω → ℝ) → ℝ}
    (hv : UpperSemicontinuousOn v (beliefs Ω)) {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω) :
    ∃ s : Splitting μ₀, s.K = Fintype.card Ω ∧ s.value v = V v μ₀ ∧
      ∀ s' : Splitting μ₀, s'.value v ≤ s.value v := by
  first
  | exact @Econ.Persuasion.exists_optimal_splitting_card ..
  | (apply @Econ.Persuasion.exists_optimal_splitting_card <;> assumption)

theorem frozen_exists_optimal_signal_card {v : (Ω → ℝ) → ℝ} (hv : UpperSemicontinuousOn v (beliefs Ω))
    {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω) :
    ∃ σ : Signal Ω (Fin (Fintype.card Ω)), signalValue v μ₀ σ = V v μ₀ := by
  first
  | exact @Econ.Persuasion.exists_optimal_signal_card ..
  | (apply @Econ.Persuasion.exists_optimal_signal_card <;> assumption)

theorem frozen_prosecutor_two_messages :
    ∃ σ : Signal (Fin 2) (Fin 2), signalValue convict prior σ = V convict prior ∧
      signalValue convict prior σ = 3 / 5 := by
  first
  | exact @Econ.Persuasion.prosecutor_two_messages ..
  | (apply @Econ.Persuasion.prosecutor_two_messages <;> assumption)

end PersuasionMessages

end Econ.Audit.BehavioralXXXII
