/-
# Frozen statements: behavioral round 74

Headline statements of `Networks/StructuralBalance.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-74.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.StructuralBalance

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXIV

section StructuralBalance
open Econ.StructuralBalance
variable {V : Type*}

theorem frozen_balance_iff (s : V → V → Bool) (hs : IsSymm s) :
    Balanced s ↔ ∃ g : V → Bool, IsSplit s g := by
  first
  | exact @Econ.StructuralBalance.balance_iff ..
  | (apply @Econ.StructuralBalance.balance_iff <;> assumption)

theorem frozen_all_enemies_not_balanced : ¬ Balanced allEnemies := by
  first
  | exact @Econ.StructuralBalance.all_enemies_not_balanced ..
  | (apply @Econ.StructuralBalance.all_enemies_not_balanced <;> assumption)

theorem frozen_all_enemies_no_split : ¬ ∃ g : Fin 3 → Bool, IsSplit allEnemies g := by
  first
  | exact @Econ.StructuralBalance.all_enemies_no_split ..
  | (apply @Econ.StructuralBalance.all_enemies_no_split <;> assumption)

end StructuralBalance

end Econ.Audit.BehavioralLXXIV
