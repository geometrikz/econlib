/-
# Frozen statements: behavioral round 43

Headline statements of `Networks/ContagionDelta.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-43.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.ContagionDelta

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLIII

section ContagionDelta
open Econ.Contagion Finset
variable {ι : Type*} [Fintype ι] (L : ι → ι → ℝ) (c : ι → ℝ)

theorem frozen_exists_clearing (hL : ∀ i j, 0 ≤ L i j) : ∃ x, IsClearing L c x := by
  first
  | exact @Econ.Contagion.exists_clearing ..
  | (apply @Econ.Contagion.exists_clearing <;> assumption)

end ContagionDelta

section ContagionDelta
open Econ.Contagion Finset


theorem frozen_deltaIslands_pbar (n : ℕ) (y δ : ℝ) (p : Fin 2 × Fin (n + 2)) :
    pbar (deltaIslands n y δ) p = y := by
  first
  | exact @Econ.Contagion.deltaIslands_pbar ..
  | (apply @Econ.Contagion.deltaIslands_pbar <;> assumption)

theorem frozen_deltaIslands_protects {n : ℕ} {y c₀ δ ε : ℝ} (hy : 0 < y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : δ * y ≤ c₀) (x : Fin 2 × Fin (n + 2) → ℝ)
    (hx : IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x) (i : Fin (n + 2)) :
    x (1, i) = y := by
  first
  | exact @Econ.Contagion.deltaIslands_protects ..
  | (apply @Econ.Contagion.deltaIslands_protects <;> assumption)

theorem frozen_deltaIslands_beat_complete {n : ℕ} {y c₀ δ ε : ℝ} (hc : 0 < c₀)
    (hy : ((2 * n + 2 : ℕ) + 1 : ℝ) * c₀ < y) (hε : ((2 * n + 2 : ℕ) + 2 : ℝ) * c₀ < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : δ * y ≤ c₀) :
    IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) (largeVec (2 * n + 2) c₀) ∧
    (∀ x, IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) x →
        ∀ k, x k < pbar (complete (2 * n + 2) y) k) ∧
      (∃ x, IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x) ∧
      ∀ x, IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x →
        ∀ i, x (1, i) = pbar (deltaIslands n y δ) (1, i) := by
  first
  | exact @Econ.Contagion.deltaIslands_beat_complete ..
  | (apply @Econ.Contagion.deltaIslands_beat_complete <;> assumption)

end ContagionDelta

end Econ.Audit.BehavioralXLIII
