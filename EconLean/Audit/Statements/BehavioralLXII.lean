/-
# Frozen statements: behavioral round 62

Headline statements of `Networks/DegreeLinkStable.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-62.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.DegreeLinkStable

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXII

section DegreeLinkStable
open Econ.NetworkFormation
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_degN_eq (g : SimpleGraph V) [DecidableRel g.Adj] (i : V) : degN g i = g.degree i := by
  first
  | exact @Econ.NetworkFormation.degN_eq ..
  | (apply @Econ.NetworkFormation.degN_eq <;> assumption)

theorem frozen_linkN_eq (g : SimpleGraph V) [DecidableRel g.Adj] : linkN g = g.edgeFinset.card := by
  first
  | exact @Econ.NetworkFormation.linkN_eq ..
  | (apply @Econ.NetworkFormation.linkN_eq <;> assumption)

theorem frozen_exists_stable_three (f : ℕ → ℕ → ℝ) :
    ∃ g : SimpleGraph (Fin 3), IsPairwiseStable (dlUtility f) g := by
  first
  | exact @Econ.NetworkFormation.exists_stable_three ..
  | (apply @Econ.NetworkFormation.exists_stable_three <;> assumption)

end DegreeLinkStable

end Econ.Audit.BehavioralLXII
