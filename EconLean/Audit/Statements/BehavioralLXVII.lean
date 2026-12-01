/-
# Frozen statements: behavioral round 67

Headline statements of `Behavioral/FriedkinJohnsenInfluence.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-67.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.FriedkinJohnsenInfluence

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXVII

section FriedkinJohnsenInfluence
open Econ.DeGroot Matrix Finset Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frozen_fj_fix_unique {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1)
    {x₀ x y : ι → ℝ} (hx : fjStep T a x₀ x = x) (hy : fjStep T a x₀ y = y) : x = y := by
  first
  | exact @Econ.DeGroot.fj_fix_unique ..
  | (apply @Econ.DeGroot.fj_fix_unique <;> assumption)

theorem frozen_fj_influence {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) :
    ∃ W : Matrix ι ι ℝ, IsStochastic W ∧ ∀ x₀ : ι → ℝ,
      fjStep T a x₀ (W *ᵥ x₀) = W *ᵥ x₀ ∧ ∀ x, fjStep T a x₀ x = x → x = W *ᵥ x₀ := by
  first
  | exact @Econ.DeGroot.fj_influence ..
  | (apply @Econ.DeGroot.fj_influence <;> assumption)

end FriedkinJohnsenInfluence

end Econ.Audit.BehavioralLXVII
