/-
# Frozen statements: behavioral round 59

Headline statements of `Networks/MyersonValue.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-59.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.MyersonValue

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLIX

section MyersonValue
open Econ.NetworkAllocation Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_unique {v : SimpleGraph V → Finset V → ℝ} {Y Y' : SimpleGraph V → V → ℝ}
    (hb : ComponentBalanced v Y) (he : EqualBonding Y)
    (hb' : ComponentBalanced v Y') (he' : EqualBonding Y') : Y = Y' := by
  first
  | exact @Econ.NetworkAllocation.unique ..
  | (apply @Econ.NetworkAllocation.unique <;> assumption)

theorem frozen_linkSplit_balanced : ComponentBalanced (V := V) linkValue linkSplit := by
  first
  | exact @Econ.NetworkAllocation.linkSplit_balanced ..
  | (apply @Econ.NetworkAllocation.linkSplit_balanced <;> assumption)

theorem frozen_linkSplit_bonding : EqualBonding (V := V) linkSplit := by
  first
  | exact @Econ.NetworkAllocation.linkSplit_bonding ..
  | (apply @Econ.NetworkAllocation.linkSplit_bonding <;> assumption)

theorem frozen_linkSplit_unique {Y : SimpleGraph V → V → ℝ}
    (hb : ComponentBalanced linkValue Y)
    (he : EqualBonding Y) : Y = linkSplit := by
  first
  | exact @Econ.NetworkAllocation.linkSplit_unique ..
  | (apply @Econ.NetworkAllocation.linkSplit_unique <;> assumption)

end MyersonValue

end Econ.Audit.BehavioralLIX
