/-
# Frozen statements: behavioral round 66

Headline statements of `Behavioral/FriedkinJohnsen.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-66.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.FriedkinJohnsen

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXVI

section FriedkinJohnsen
open Econ.DeGroot Matrix Finset Filter Topology
variable {ι : Type*} [Fintype ι]

theorem frozen_fjStep_lipschitz {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (x₀ x y : ι → ℝ) :
    dist (fjStep T a x₀ x) (fjStep T a x₀ y) ≤ ā * dist x y := by
  first
  | exact @Econ.DeGroot.fjStep_lipschitz ..
  | (apply @Econ.DeGroot.fjStep_lipschitz <;> assumption)

theorem frozen_fjStep_contracting {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) (x₀ : ι → ℝ) :
    ContractingWith ⟨ā, hā⟩ (fjStep T a x₀) := by
  first
  | exact @Econ.DeGroot.fjStep_contracting ..
  | (apply @Econ.DeGroot.fjStep_contracting <;> assumption)

theorem frozen_fj_converges {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) (x₀ : ι → ℝ) :
    ∃! x : ι → ℝ, fjStep T a x₀ x = x ∧
      ∀ y, Tendsto (fun t => (fjStep T a x₀)^[t] y) atTop (𝓝 x) := by
  first
  | exact @Econ.DeGroot.fj_converges ..
  | (apply @Econ.DeGroot.fj_converges <;> assumption)

theorem frozen_fj_fix_mem {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) {x₀ x : ι → ℝ} (hx : fjStep T a x₀ x = x)
    {lo hi : ℝ} (hlo : ∀ j, lo ≤ x₀ j) (hhi : ∀ j, x₀ j ≤ hi) (i : ι) :
    lo ≤ x i ∧ x i ≤ hi := by
  first
  | exact @Econ.DeGroot.fj_fix_mem ..
  | (apply @Econ.DeGroot.fj_fix_mem <;> assumption)

theorem frozen_swap_disagree :
    ∀ y, Tendsto (fun t => (fjStep swap (fun _ => 1 / 2) ![1, 0])^[t] y) atTop
      (𝓝 ![2 / 3, 1 / 3]) := by
  first
  | exact @Econ.DeGroot.swap_disagree ..
  | (apply @Econ.DeGroot.swap_disagree <;> assumption)

end FriedkinJohnsen

end Econ.Audit.BehavioralLXVI
