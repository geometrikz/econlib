/-
# Frozen statements: behavioral round 64

Headline statements of `Networks/BestShotExistence.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-64.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BestShotExistence

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXIV

section BestShotExistence
open Econ.NetworkGames Finset
variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ}

theorem frozen_exists_equilibrium (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) :
    ∃ σ p, IsEquilibrium c D w σ p := by
  first
  | exact @Econ.NetworkGames.exists_equilibrium ..
  | (apply @Econ.NetworkGames.exists_equilibrium <;> assumption)

end BestShotExistence

end Econ.Audit.BehavioralLXIV
