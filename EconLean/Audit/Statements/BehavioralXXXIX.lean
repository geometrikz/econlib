/-
# Frozen statements: behavioral round 39

Headline statements of `Networks/Contagion.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-39.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.Contagion

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXIX

section Contagion
open Econ.Contagion Finset


theorem frozen_complete_pbar (n : ℕ) (y : ℝ) (i : Fin (n + 2)) : pbar (complete n y) i = y := by
  first
  | exact @Econ.Contagion.complete_pbar ..
  | (apply @Econ.Contagion.complete_pbar <;> assumption)

theorem frozen_ring_pbar (n : ℕ) (y : ℝ) (i : Fin (n + 2)) : pbar (ring n y) i = y := by
  first
  | exact @Econ.Contagion.ring_pbar ..
  | (apply @Econ.Contagion.ring_pbar <;> assumption)

theorem frozen_complete_greatest {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 1) * c₀) :
    IsClearing (complete n y) (shocked c₀ ε) (completeVec n y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete n y) (shocked c₀ ε) x →
        x ≤ completeVec n y (min y (ε - c₀)) := by
  first
  | exact @Econ.Contagion.complete_greatest ..
  | (apply @Econ.Contagion.complete_greatest <;> assumption)

theorem frozen_complete_default_iff {n : ℕ} {y s₀ : ℝ} (k : Fin (n + 2)) :
    completeVec n y s₀ k < pbar (complete n y) k ↔ k = 0 ∧ 0 < s₀ := by
  first
  | exact @Econ.Contagion.complete_default_iff ..
  | (apply @Econ.Contagion.complete_default_iff <;> assumption)

theorem frozen_ring_greatest {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hc : 0 < c₀) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 1) * c₀) :
    IsClearing (ring n y) (shocked c₀ ε) (ringVec n y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring n y) (shocked c₀ ε) x → x ≤ ringVec n y c₀ (min y (ε - c₀)) := by
  first
  | exact @Econ.Contagion.ring_greatest ..
  | (apply @Econ.Contagion.ring_greatest <;> assumption)

theorem frozen_ring_default_iff {n : ℕ} {y c₀ s₀ : ℝ} (k : Fin (n + 2)) :
    ringVec n y c₀ s₀ k < pbar (ring n y) k ↔ (k : ℝ) * c₀ < s₀ := by
  first
  | exact @Econ.Contagion.ring_default_iff ..
  | (apply @Econ.Contagion.ring_default_iff <;> assumption)

theorem frozen_ring_more_fragile {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hc : 0 < c₀) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 2) * c₀) (hbig : c₀ < min y (ε - c₀)) :
    
    (IsClearing (complete (n + 1) y) (shocked c₀ ε) (completeVec (n + 1) y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε) x →
        x ≤ completeVec (n + 1) y (min y (ε - c₀))) ∧
    (IsClearing (ring (n + 1) y) (shocked c₀ ε) (ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε) x →
        x ≤ ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
    (∀ k : Fin (n + 3),
        completeVec (n + 1) y (min y (ε - c₀)) k < pbar (complete (n + 1) y) k ↔ k = 0) ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 0 < pbar (ring (n + 1) y) 0 ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 1 < pbar (ring (n + 1) y) 1 := by
  first
  | exact @Econ.Contagion.ring_more_fragile ..
  | (apply @Econ.Contagion.ring_more_fragile <;> assumption)

end Contagion

end Econ.Audit.BehavioralXXXIX
