/-
# Frozen statements: behavioral round 40

Headline statements of `Networks/ContagionLarge.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-40.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ContagionLarge

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXL

section ContagionLarge
open Econ.Contagion Finset


theorem frozen_complete_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin (n + 2) → ℝ) :
    IsClearing (complete n y) (shocked c₀ ε) x ↔ x = largeVec n c₀ := by
  first
  | exact @Econ.Contagion.complete_large_unique ..
  | (apply @Econ.Contagion.complete_large_unique <;> assumption)

theorem frozen_complete_large_all_default {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (k : Fin (n + 2)) : largeVec n c₀ k < pbar (complete n y) k := by
  first
  | exact @Econ.Contagion.complete_large_all_default ..
  | (apply @Econ.Contagion.complete_large_all_default <;> assumption)

theorem frozen_complete_phase_transition {n : ℕ} {y c₀ ε ε' : ℝ} (hc : 0 < c₀)
    (hy : (n + 1) * c₀ < y) (hε1 : c₀ < ε) (hε2 : ε ≤ (n + 2) * c₀)
    (hε' : (n + 2) * c₀ < ε') :
    (∀ x, IsClearing (complete n y) (shocked c₀ ε) x →
        x ≤ completeVec n y (min y (ε - c₀))) ∧
      IsClearing (complete n y) (shocked c₀ ε) (completeVec n y (min y (ε - c₀))) ∧
      (∀ k, completeVec n y (min y (ε - c₀)) k < pbar (complete n y) k ↔ k = 0) ∧
      IsClearing (complete n y) (shocked c₀ ε') (largeVec n c₀) ∧
      ∀ x, IsClearing (complete n y) (shocked c₀ ε') x → ∀ k, x k < pbar (complete n y) k := by
  first
  | exact @Econ.Contagion.complete_phase_transition ..
  | (apply @Econ.Contagion.complete_phase_transition <;> assumption)

end ContagionLarge

end Econ.Audit.BehavioralXL
