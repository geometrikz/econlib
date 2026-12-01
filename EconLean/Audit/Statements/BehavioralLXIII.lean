/-
# Frozen statements: behavioral round 63

Headline statements of `Networks/BestShotDegree.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-63.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.BestShotDegree

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXIII

section BestShotDegree
open Econ.NetworkGames Finset
variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ} {σ : ℕ → ℝ} {p : ℝ}

theorem frozen_p_pos (hc : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1)
    (h : IsEquilibrium c D w σ p) : 0 < p := by
  first
  | exact @Econ.NetworkGames.p_pos ..
  | (apply @Econ.NetworkGames.p_pos <;> assumption)

theorem frozen_p_le_one (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1)
    (h : IsEquilibrium c D w σ p) : p ≤ 1 := by
  first
  | exact @Econ.NetworkGames.p_le_one ..
  | (apply @Econ.NetworkGames.p_le_one <;> assumption)

theorem frozen_p_lt_one (hc : 0 < c) (hD : ∀ k ∈ D, 1 ≤ k) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p) : p < 1 := by
  first
  | exact @Econ.NetworkGames.p_lt_one ..
  | (apply @Econ.NetworkGames.p_lt_one <;> assumption)

theorem frozen_full_of_lt (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hkk : k < k') (hpos : 0 < σ k') : σ k = 1 := by
  exact Econ.NetworkGames.full_of_lt hc0 hc1 hD hw hsum h hkk hpos

theorem frozen_antitone (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hkk : k ≤ k') : σ k' ≤ σ k := by
  exact Econ.NetworkGames.antitone hc0 hc1 hD hw hsum h hkk

theorem frozen_mixed_unique (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hk : 0 < σ k ∧ σ k < 1) (hk' : 0 < σ k' ∧ σ k' < 1) : k = k' := by
  exact Econ.NetworkGames.mixed_unique hc0 hc1 hD hw hsum h hk hk'

theorem frozen_example_isEquilibrium (hc0 : 0 < c) (hc1 : c < 1) :
    IsEquilibrium c {1} (fun _ => 1)
      (fun k => if k = 0 then 1 else if k = 1 then 1 - c else 0) (1 - c) := by
  first
  | exact @Econ.NetworkGames.example_isEquilibrium ..
  | (apply @Econ.NetworkGames.example_isEquilibrium <;> assumption)

end BestShotDegree

end Econ.Audit.BehavioralLXIII
