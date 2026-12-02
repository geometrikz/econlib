/-
# Frozen statements: behavioral round 77

Headline statements of `Networks/MajorityDynamics.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-77.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.MajorityDynamics

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXVII

section MajorityDynamics
open Econ.MajorityDynamics Finset
variable {V : Type*} [Fintype V]

theorem frozen_lyap_diff (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i) (x : V → Bool) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) - lyap A θ x (step A θ x) =
      -∑ i, (s (step A θ (step A θ x) i) - s (x i)) * (field A (step A θ x) i - θ i) := by
  first
  | exact @Econ.MajorityDynamics.lyap_diff ..
  | (apply @Econ.MajorityDynamics.lyap_diff <;> assumption)

theorem frozen_lyap_le (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i) (x : V → Bool) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) ≤ lyap A θ x (step A θ x) := by
  first
  | exact @Econ.MajorityDynamics.lyap_le ..
  | (apply @Econ.MajorityDynamics.lyap_le <;> assumption)

theorem frozen_lyap_strict (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hθ : NoTies A θ) (x : V → Bool) (hx : step A θ (step A θ x) ≠ x) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) < lyap A θ x (step A θ x) := by
  first
  | exact @Econ.MajorityDynamics.lyap_strict ..
  | (apply @Econ.MajorityDynamics.lyap_strict <;> assumption)

theorem frozen_step_double (A : V → V → ℤ) (θ : V → ℤ) :
    step (fun i j => 2 * A i j) (fun i => 2 * θ i + 1) = step A θ := by
  first
  | exact @Econ.MajorityDynamics.step_double ..
  | (apply @Econ.MajorityDynamics.step_double <;> assumption)

theorem frozen_eventually_period_two [DecidableEq V] (A : V → V → ℤ) (θ : V → ℤ)
    (hA : ∀ i j, A i j = A j i) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → (step A θ)^[t + 2] x₀ = (step A θ)^[t] x₀ := by
  first
  | exact @Econ.MajorityDynamics.eventually_period_two ..
  | (apply @Econ.MajorityDynamics.eventually_period_two <;> assumption)

theorem frozen_majority_period_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → (step (fun i j => if G.Adj i j then 1 else 0) 0)^[t + 2] x₀ =
      (step (fun i j => if G.Adj i j then 1 else 0) 0)^[t] x₀ := by
  first
  | exact @Econ.MajorityDynamics.majority_period_two ..
  | (apply @Econ.MajorityDynamics.majority_period_two <;> assumption)

end MajorityDynamics

end Econ.Audit.BehavioralLXXVII
