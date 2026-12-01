/-
# Frozen statements: behavioral round 69

Headline statements of `Networks/MyersonExistence.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-69.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.MyersonExistence

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXIX

section MyersonExistence
open Econ.NetworkAllocation Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_restrict_congr (u : Finset V → ℝ) {g g' : SimpleGraph V} {S : Finset V}
    (h : ∀ a ∈ S, ∀ b ∈ S, (g.Adj a b ↔ g'.Adj a b)) :
    restrictGame u g S = restrictGame u g' S := by
  first
  | exact @Econ.NetworkAllocation.restrict_congr ..
  | (apply @Econ.NetworkAllocation.restrict_congr <;> assumption)

theorem frozen_restrict_decomp (u : Finset V → ℝ) (g : SimpleGraph V) (S : Finset V) :
    restrictGame u g S = ∑ D ∈ univ.image (comp g), restrictGame u g (S ∩ D) := by
  first
  | exact @Econ.NetworkAllocation.restrict_decomp ..
  | (apply @Econ.NetworkAllocation.restrict_decomp <;> assumption)

theorem frozen_myerson_bonding (u : Finset V → ℝ) : EqualBonding (myerson u) := by
  first
  | exact @Econ.NetworkAllocation.myerson_bonding ..
  | (apply @Econ.NetworkAllocation.myerson_bonding <;> assumption)

theorem frozen_myerson_balanced (u : Finset V → ℝ) :
    ComponentBalanced (fun _ C => u C) (myerson u) := by
  first
  | exact @Econ.NetworkAllocation.myerson_balanced ..
  | (apply @Econ.NetworkAllocation.myerson_balanced <;> assumption)

theorem frozen_myerson_iff (u : Finset V → ℝ) (Y : SimpleGraph V → V → ℝ) :
    (ComponentBalanced (fun _ C => u C) Y ∧ EqualBonding Y) ↔ Y = myerson u := by
  first
  | exact @Econ.NetworkAllocation.myerson_iff ..
  | (apply @Econ.NetworkAllocation.myerson_iff <;> assumption)

end MyersonExistence

end Econ.Audit.BehavioralLXIX
