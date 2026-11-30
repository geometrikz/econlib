/-
# Frozen statements: behavioral round 36

Headline statements of `Networks/EisenbergNoe.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-36.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.EisenbergNoe

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXVI

section EisenbergNoe
open Econ.EisenbergNoe Finset
variable {ι : Type*} [Fintype ι] (N : Network ι)

theorem frozen_exists_greatest :
    ∃ x, N.IsClearing x ∧ ∀ y, 0 ≤ y → y ≤ N.Φ y → y ≤ x := by
  first
  | exact @Econ.EisenbergNoe.Network.exists_greatest ..
  | (apply @Econ.EisenbergNoe.Network.exists_greatest <;> assumption)

theorem frozen_exists_least :
    ∃ x, N.IsClearing x ∧ ∀ y, 0 ≤ y → N.Φ y ≤ y → x ≤ y := by
  first
  | exact @Econ.EisenbergNoe.Network.exists_least ..
  | (apply @Econ.EisenbergNoe.Network.exists_least <;> assumption)

theorem frozen_greatest_clearing : ∃ x, N.IsClearing x ∧ ∀ y, N.IsClearing y → y ≤ x := by
  first
  | exact @Econ.EisenbergNoe.Network.greatest_clearing ..
  | (apply @Econ.EisenbergNoe.Network.greatest_clearing <;> assumption)

theorem frozen_least_clearing : ∃ x, N.IsClearing x ∧ ∀ y, N.IsClearing y → x ≤ y := by
  first
  | exact @Econ.EisenbergNoe.Network.least_clearing ..
  | (apply @Econ.EisenbergNoe.Network.least_clearing <;> assumption)

theorem frozen_clearing_unique (he : ∀ i, 0 < N.e i) {x y : ι → ℝ} (hx : N.IsClearing x)
    (hy : N.IsClearing y) : x = y := by
  first
  | exact @Econ.EisenbergNoe.Network.clearing_unique ..
  | (apply @Econ.EisenbergNoe.Network.clearing_unique <;> assumption)

theorem frozen_equity_nonneg {x : ι → ℝ} (hx : N.IsClearing x) (i : ι) : 0 ≤ N.equity x i := by
  first
  | exact @Econ.EisenbergNoe.Network.equity_nonneg ..
  | (apply @Econ.EisenbergNoe.Network.equity_nonneg <;> assumption)

theorem frozen_equity_eq_zero_of_default {x : ι → ℝ} (hx : N.IsClearing x) {i : ι}
    (hi : x i < N.pbar i) : N.equity x i = 0 := by
  first
  | exact @Econ.EisenbergNoe.Network.equity_eq_zero_of_default ..
  | (apply @Econ.EisenbergNoe.Network.equity_eq_zero_of_default <;> assumption)

theorem frozen_total_equity {x : ι → ℝ} (hx : N.IsClearing x) :
    ∑ i, N.equity x i = ∑ i, N.e i := by
  first
  | exact @Econ.EisenbergNoe.Network.total_equity ..
  | (apply @Econ.EisenbergNoe.Network.total_equity <;> assumption)

theorem frozen_clearing_le_of_e_le (N' : Network ι) (hL : N.L = N'.L) (he : N.e ≤ N'.e)
    {x x' : ι → ℝ} (hx : N.IsClearing x)
    (hmax : ∀ y, N'.IsClearing y → y ≤ x') : x ≤ x' := by
  first
  | exact @Econ.EisenbergNoe.Network.clearing_le_of_e_le ..
  | (apply @Econ.EisenbergNoe.Network.clearing_le_of_e_le <;> assumption)

end EisenbergNoe

section EisenbergNoe
open Econ.EisenbergNoe Finset


theorem frozen_mutualDebt_clearing {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mutualDebt.IsClearing (fun _ => t) := by
  first
  | exact @Econ.EisenbergNoe.mutualDebt_clearing ..
  | (apply @Econ.EisenbergNoe.mutualDebt_clearing <;> assumption)

theorem frozen_mutualDebt_not_unique :
    ∃ x y, mutualDebt.IsClearing x ∧ mutualDebt.IsClearing y ∧ x ≠ y := by
  first
  | exact @Econ.EisenbergNoe.mutualDebt_not_unique ..
  | (apply @Econ.EisenbergNoe.mutualDebt_not_unique <;> assumption)

theorem frozen_chain_clearing_iff (x : Fin 3 → ℝ) :
    chain.IsClearing x ↔ x = ![1 / 2, 3 / 4, 0] := by
  first
  | exact @Econ.EisenbergNoe.chain_clearing_iff ..
  | (apply @Econ.EisenbergNoe.chain_clearing_iff <;> assumption)

theorem frozen_chain_contagion {x : Fin 3 → ℝ} (hx : chain.IsClearing x) :
    x 1 < chain.pbar 1 ∧ chain.pbar 1 ≤ chain.e 1 + chain.L 0 1 := by
  first
  | exact @Econ.EisenbergNoe.chain_contagion ..
  | (apply @Econ.EisenbergNoe.chain_contagion <;> assumption)

end EisenbergNoe

end Econ.Audit.BehavioralXXXVI
