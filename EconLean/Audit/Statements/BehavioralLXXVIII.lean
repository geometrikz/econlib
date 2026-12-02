/-
# Frozen statements: behavioral round 78

Headline statements of `Networks/AsyncMajority.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-78.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.AsyncMajority

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXVIII

section AsyncMajority
open Econ.MajorityDynamics Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem frozen_energy_update (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (x : V → Bool) (i : V) (b : Bool) :
    energy A θ (Function.update x i b) - energy A θ x =
      -2 * (s b - s (x i)) * (field A x i - θ i) - (s b - s (x i)) ^ 2 * A i i := by
  first
  | exact @Econ.MajorityDynamics.energy_update ..
  | (apply @Econ.MajorityDynamics.energy_update <;> assumption)

theorem frozen_energy_strict (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (hθ : NoTies A θ) (x : V → Bool) (i : V)
    (hx : upd A θ i x ≠ x) : energy A θ (upd A θ i x) < energy A θ x := by
  first
  | exact @Econ.MajorityDynamics.energy_strict ..
  | (apply @Econ.MajorityDynamics.energy_strict <;> assumption)

theorem frozen_async_converges (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (σ : ℕ → V) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → traj A θ σ x₀ t = traj A θ σ x₀ T := by
  first
  | exact @Econ.MajorityDynamics.async_converges ..
  | (apply @Econ.MajorityDynamics.async_converges <;> assumption)

theorem frozen_async_stable (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (σ : ℕ → V) (hfair : ∀ i T, ∃ t, T ≤ t ∧ σ t = i)
    (x₀ : V → Bool) :
    ∃ T, (∀ t, T ≤ t → traj A θ σ x₀ t = traj A θ σ x₀ T) ∧
      step A θ (traj A θ σ x₀ T) = traj A θ σ x₀ T := by
  first
  | exact @Econ.MajorityDynamics.async_stable ..
  | (apply @Econ.MajorityDynamics.async_stable <;> assumption)

theorem frozen_async_majority (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V)
    (hfair : ∀ i T, ∃ t, T ≤ t ∧ σ t = i) (x₀ : V → Bool) :
    ∃ T, (∀ t, T ≤ t → traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ t =
        traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T) ∧
      step (fun i j => if G.Adj i j then 1 else 0) 0
          (traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T) =
        traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T := by
  first
  | exact @Econ.MajorityDynamics.async_majority ..
  | (apply @Econ.MajorityDynamics.async_majority <;> assumption)

theorem frozen_selfInhibit_never_settles :
    ¬ ∃ T, ∀ t, T ≤ t → traj (fun _ _ : Unit => (-1 : ℤ)) 0 (fun _ => ()) (fun _ => true) t =
      traj (fun _ _ : Unit => (-1 : ℤ)) 0 (fun _ => ()) (fun _ => true) T := by
  first
  | exact @Econ.MajorityDynamics.selfInhibit_never_settles ..
  | (apply @Econ.MajorityDynamics.selfInhibit_never_settles <;> assumption)

end AsyncMajority

end Econ.Audit.BehavioralLXXVIII
