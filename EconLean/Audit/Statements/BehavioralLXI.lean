/-
# Frozen statements: behavioral round 61

Headline statements of `Networks/ImprovingCycle.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-61.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ImprovingCycle

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXI

section ImprovingCycle
open Econ.NetworkFormation
open scoped Classical


theorem frozen_not_stable (g : SimpleGraph (Fin 3)) : ¬ IsPairwiseStable cycleUtility g := by
  first
  | exact @Econ.NetworkFormation.not_stable ..
  | (apply @Econ.NetworkFormation.not_stable <;> assumption)

theorem frozen_improving_cycle :
    Relation.TransGen (Improves cycleUtility) (SimpleGraph.edge 0 1) (SimpleGraph.edge 0 1) := by
  first
  | exact @Econ.NetworkFormation.improving_cycle ..
  | (apply @Econ.NetworkFormation.improving_cycle <;> assumption)

end ImprovingCycle

end Econ.Audit.BehavioralLXI
