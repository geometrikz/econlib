/-
# Frozen statements: behavioral round 75

Headline statements of `Networks/WeakBalance.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-75.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.WeakBalance

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXV

section WeakBalance
open Econ.StructuralBalance
variable {V : Type*}

theorem frozen_weakBalance_iff (s : V → V → Bool) (hs : IsSymm s) :
    WeaklyBalanced s ↔ ∃ c : Setoid V, IsClustering s c := by
  first
  | exact @Econ.StructuralBalance.weakBalance_iff ..
  | (apply @Econ.StructuralBalance.weakBalance_iff <;> assumption)

theorem frozen_balanced_weaklyBalanced (s : V → V → Bool) (hb : Balanced s) : WeaklyBalanced s := by
  first
  | exact @Econ.StructuralBalance.balanced_weaklyBalanced ..
  | (apply @Econ.StructuralBalance.balanced_weaklyBalanced <;> assumption)

theorem frozen_clustering_unique (s : V → V → Bool) {c c' : Setoid V} (hc : IsClustering s c)
    (hc' : IsClustering s c') : c = c' := by
  first
  | exact @Econ.StructuralBalance.clustering_unique ..
  | (apply @Econ.StructuralBalance.clustering_unique <;> assumption)

theorem frozen_all_enemies_clustering : IsClustering allEnemies ⊥ := by
  first
  | exact @Econ.StructuralBalance.all_enemies_clustering ..
  | (apply @Econ.StructuralBalance.all_enemies_clustering <;> assumption)

theorem frozen_weak_strictly_weaker :
    ∃ s : Fin 3 → Fin 3 → Bool, IsSymm s ∧ WeaklyBalanced s ∧ ¬ Balanced s := by
  first
  | exact @Econ.StructuralBalance.weak_strictly_weaker ..
  | (apply @Econ.StructuralBalance.weak_strictly_weaker <;> assumption)

end WeakBalance

end Econ.Audit.BehavioralLXXV
