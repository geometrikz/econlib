/-
# Frozen statements: behavioral round 42

Headline statements of `Networks/ContagionIslands.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-42.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ContagionIslands

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLII

section ContagionIslands
open Econ.Contagion Finset


theorem frozen_islands_pbar (n : ℕ) (y : ℝ) (p : Fin 2 × Fin (n + 2)) :
    pbar (islands n y) p = pbar (complete n y) p.2 := by
  first
  | exact @Econ.Contagion.islands_pbar ..
  | (apply @Econ.Contagion.islands_pbar <;> assumption)

theorem frozen_islands_clearing_iff (n : ℕ) (y : ℝ) (c x : Fin 2 × Fin (n + 2) → ℝ) :
    IsClearing (islands n y) c x ↔
      ∀ a, IsClearing (complete n y) (fun i => c (a, i)) (fun i => x (a, i)) := by
  first
  | exact @Econ.Contagion.islands_clearing_iff ..
  | (apply @Econ.Contagion.islands_clearing_iff <;> assumption)

theorem frozen_complete_noshock_unique {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : 0 < y)
    (x : Fin (n + 2) → ℝ) :
    IsClearing (complete n y) (fun _ => c₀) x ↔ x = fun _ => y := by
  first
  | exact @Econ.Contagion.complete_noshock_unique ..
  | (apply @Econ.Contagion.complete_noshock_unique <;> assumption)

theorem frozen_islands_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin 2 × Fin (n + 2) → ℝ) :
    IsClearing (islands n y) (islandShock n c₀ ε) x ↔ x = islandVec n y c₀ := by
  first
  | exact @Econ.Contagion.islands_large_unique ..
  | (apply @Econ.Contagion.islands_large_unique <;> assumption)

theorem frozen_islands_beat_complete {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀)
    (hy : ((2 * n + 2 : ℕ) + 1 : ℝ) * c₀ < y) (hε : ((2 * n + 2 : ℕ) + 2 : ℝ) * c₀ < ε) :
    (IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) (largeVec (2 * n + 2) c₀) ∧
      ∀ x, IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) x →
        ∀ k, x k < pbar (complete (2 * n + 2) y) k) ∧
    IsClearing (islands n y) (islandShock n c₀ ε) (islandVec n y c₀) ∧
      ∀ x, IsClearing (islands n y) (islandShock n c₀ ε) x →
        ∀ p, (x p < pbar (islands n y) p ↔ p.1 = 0) := by
  first
  | exact @Econ.Contagion.islands_beat_complete ..
  | (apply @Econ.Contagion.islands_beat_complete <;> assumption)

end ContagionIslands

end Econ.Audit.BehavioralXLII
