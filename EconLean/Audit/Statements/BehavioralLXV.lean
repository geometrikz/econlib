/-
# Frozen statements: behavioral round 65

Headline statements of `Networks/ComplementsDegree.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-65.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ComplementsDegree

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXV

section ComplementsDegree
open Econ.NetworkGames Finset
variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ} {σ : ℕ → ℝ} {p : ℝ}

theorem frozen_comp_one_of_lt (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ} (hkk : k < k')
    (hpos : 0 < σ k) : σ k' = 1 := by
  exact Econ.NetworkGames.comp_one_of_lt hc0 hc1 hw hsum h hkk hpos

theorem frozen_comp_monotone (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ}
    (hkk : k ≤ k') : σ k ≤ σ k' := by
  exact Econ.NetworkGames.comp_monotone hc0 hc1 hw hsum h hkk

theorem frozen_comp_mixed_unique (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ}
    (hk : 0 < σ k ∧ σ k < 1) (hk' : 0 < σ k' ∧ σ k' < 1) : k = k' := by
  exact Econ.NetworkGames.comp_mixed_unique hc0 hc1 hw hsum h hk hk'

theorem frozen_zero_isEquilibrium (hc0 : 0 < c) : IsCompEquilibrium c D w (fun _ => 0) 0 := by
  first
  | exact @Econ.NetworkGames.zero_isEquilibrium ..
  | (apply @Econ.NetworkGames.zero_isEquilibrium <;> assumption)

theorem frozen_full_isEquilibrium (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hsum : ∑ k ∈ D, w k = 1) :
    IsCompEquilibrium c D w (fun k => if k = 0 then 0 else 1) 1 := by
  first
  | exact @Econ.NetworkGames.full_isEquilibrium ..
  | (apply @Econ.NetworkGames.full_isEquilibrium <;> assumption)

end ComplementsDegree

end Econ.Audit.BehavioralLXV
