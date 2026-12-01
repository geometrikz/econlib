/-
# Frozen statements: behavioral round 60

Headline statements of `Networks/ImprovingPaths.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-60.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ImprovingPaths

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLX

section ImprovingPaths
open Econ.NetworkFormation Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem frozen_stable_iff (u : SimpleGraph V → V → ℝ) (g : SimpleGraph V) :
    IsPairwiseStable u g ↔ ∀ g', ¬ Improves u g g' := by
  first
  | exact @Econ.NetworkFormation.stable_iff ..
  | (apply @Econ.NetworkFormation.stable_iff <;> assumption)

theorem frozen_exists_stable_of_acyclic (u : SimpleGraph V → V → ℝ)
    (h : ∀ g, ¬ Relation.TransGen (Improves u) g g) : ∃ g, IsPairwiseStable u g := by
  first
  | exact @Econ.NetworkFormation.exists_stable_of_acyclic ..
  | (apply @Econ.NetworkFormation.exists_stable_of_acyclic <;> assumption)

theorem frozen_exists_stable_of_potential (u : SimpleGraph V → V → ℝ)
    (P : SimpleGraph V → ℝ)
    (hP : ∀ g g', Improves u g g' → P g < P g') : ∃ g, IsPairwiseStable u g := by
  first
  | exact @Econ.NetworkFormation.exists_stable_of_potential ..
  | (apply @Econ.NetworkFormation.exists_stable_of_potential <;> assumption)

theorem frozen_degree_potential (g g' : SimpleGraph V) (h : Improves degreeUtility g g') :
    (NetworkAllocation.adjCount g : ℝ) < NetworkAllocation.adjCount g' := by
  first
  | exact @Econ.NetworkFormation.degree_potential ..
  | (apply @Econ.NetworkFormation.degree_potential <;> assumption)

theorem frozen_top_stable_degree : IsPairwiseStable degreeUtility (⊤ : SimpleGraph V) := by
  first
  | exact @Econ.NetworkFormation.top_stable_degree ..
  | (apply @Econ.NetworkFormation.top_stable_degree <;> assumption)

end ImprovingPaths

end Econ.Audit.BehavioralLX
