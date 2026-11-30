/-
# Frozen statements: behavioral round 41

Headline statements of `Networks/ContagionRingLarge.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-41.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ContagionRingLarge

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLI

section ContagionRingLarge
open Econ.Contagion Finset


theorem frozen_ring_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin (n + 2) → ℝ) :
    IsClearing (ring n y) (shocked c₀ ε) x ↔ x = ringLargeVec n c₀ := by
  first
  | exact @Econ.Contagion.ring_large_unique ..
  | (apply @Econ.Contagion.ring_large_unique <;> assumption)

theorem frozen_ring_large_all_default {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (k : Fin (n + 2)) : ringLargeVec n c₀ k < pbar (ring n y) k := by
  first
  | exact @Econ.Contagion.ring_large_all_default ..
  | (apply @Econ.Contagion.ring_large_all_default <;> assumption)

theorem frozen_large_shock_equalizes {n : ℕ} {y c₀ ε ε' : ℝ} (hc : 0 < c₀)
    (hy : ((n + 1 : ℕ) + 1 : ℝ) * c₀ < y) (hε1 : 2 * c₀ < ε)
    (hε2 : ε ≤ ((n + 1 : ℕ) + 2 : ℝ) * c₀) (hε' : ((n + 1 : ℕ) + 2 : ℝ) * c₀ < ε') :
    
    ((IsClearing (complete (n + 1) y) (shocked c₀ ε) (completeVec (n + 1) y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε) x →
        x ≤ completeVec (n + 1) y (min y (ε - c₀))) ∧
    (IsClearing (ring (n + 1) y) (shocked c₀ ε) (ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε) x →
        x ≤ ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
    (∀ k : Fin (n + 3),
        completeVec (n + 1) y (min y (ε - c₀)) k < pbar (complete (n + 1) y) k ↔ k = 0) ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 0 < pbar (ring (n + 1) y) 0 ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 1 < pbar (ring (n + 1) y) 1) ∧
    
      IsClearing (complete (n + 1) y) (shocked c₀ ε') (largeVec (n + 1) c₀) ∧
      IsClearing (ring (n + 1) y) (shocked c₀ ε') (ringLargeVec (n + 1) c₀) ∧
      (∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε') x →
        ∀ k, x k < pbar (complete (n + 1) y) k) ∧
      (∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε') x →
        ∀ k, x k < pbar (ring (n + 1) y) k) := by
  first
  | exact @Econ.Contagion.large_shock_equalizes ..
  | (apply @Econ.Contagion.large_shock_equalizes <;> assumption)

end ContagionRingLarge

end Econ.Audit.BehavioralXLI
