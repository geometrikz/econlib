/-
# Frozen statements: behavioral round 33

Headline statements of `Behavioral/ShroudedEducation.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-33.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.ShroudedEducation

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXIII

section ShroudedEducation
open Econ.Shrouding Econ.Shrouding.Market
variable (M : Market)

theorem frozen_profitEducate_one (p pa : ℝ) : M.profitEducate 1 p pa = M.profitUnshrouded p pa := by
  first
  | exact @Econ.Shrouding.Market.profitEducate_one ..
  | (apply @Econ.Shrouding.Market.profitEducate_one <;> assumption)

theorem frozen_profitEducate_zero (p pa : ℝ) : M.profitEducate 0 p pa = M.profitShrouded p pa := by
  first
  | exact @Econ.Shrouding.Market.profitEducate_zero ..
  | (apply @Econ.Shrouding.Market.profitEducate_zero <;> assumption)

theorem frozen_profitEducate_nonpos (hα0 : 0 ≤ M.α) (hα1 : M.α ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hce : M.cA ≤ M.e) (hcurse : M.e - M.cA ≤ M.α * (M.vA - M.cA)) {p pa : ℝ}
    (hpa : pa ≤ M.vA) : M.profitEducate lam p pa ≤ 0 := by
  first
  | exact @Econ.Shrouding.Market.profitEducate_nonpos ..
  | (apply @Econ.Shrouding.Market.profitEducate_nonpos <;> assumption)

theorem frozen_profitEducate_pos (lam : ℝ) (h : M.α * (M.vA - M.cA) < M.e - M.cA) :
    M.profitEducate lam M.pStar M.e = M.e - M.cA - M.α * (M.vA - M.cA) ∧
      0 < M.profitEducate lam M.pStar M.e := by
  first
  | exact @Econ.Shrouding.Market.profitEducate_pos ..
  | (apply @Econ.Shrouding.Market.profitEducate_pos <;> assumption)

theorem frozen_shrouded_equilibrium_iff (hα0 : 0 ≤ M.α) (hα1 : M.α ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hce : M.cA ≤ M.e) (hev : M.e ≤ M.vA) :
    (∀ p pa, pa ≤ M.vA → M.profitShrouded p pa ≤ 0 ∧ M.profitEducate lam p pa ≤ 0) ↔
      M.e - M.cA ≤ M.α * (M.vA - M.cA) := by
  first
  | exact @Econ.Shrouding.Market.shrouded_equilibrium_iff ..
  | (apply @Econ.Shrouding.Market.shrouded_equilibrium_iff <;> assumption)

theorem frozen_example_shrouded :
    ∀ p pa, pa ≤ (example_market (1 / 2)).vA →
      (example_market (1 / 2)).profitShrouded p pa ≤ 0 ∧
        (example_market (1 / 2)).profitEducate (1 / 2) p pa ≤ 0 := by
  first
  | exact @Econ.Shrouding.Market.example_shrouded ..
  | (apply @Econ.Shrouding.Market.example_shrouded <;> assumption)

theorem frozen_example_unshrouded :
    0 < (example_market (1 / 4)).profitEducate (1 / 2) (example_market (1 / 4)).pStar
      (example_market (1 / 4)).e := by
  first
  | exact @Econ.Shrouding.Market.example_unshrouded ..
  | (apply @Econ.Shrouding.Market.example_unshrouded <;> assumption)

end ShroudedEducation

end Econ.Audit.BehavioralXXXIII
