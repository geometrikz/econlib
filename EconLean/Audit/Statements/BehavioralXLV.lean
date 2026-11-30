/-
# Frozen statements: behavioral round 45

Headline statements of `Networks/JacksonWolinskyEfficiency.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-45.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.JacksonWolinskyEfficiency

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLV

section JacksonWolinskyEfficiency
open Econ.JacksonWolinsky SimpleGraph Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem frozen_card_nonroots_le :
    (univ.filter fun i => root G i ≠ i).card ≤ G.edgeFinset.card := by
  first
  | exact @Econ.JacksonWolinsky.card_nonroots_le ..
  | (apply @Econ.JacksonWolinsky.card_nonroots_le <;> assumption)

theorem frozen_sum_inv_comp :
    ∑ i, (1 : ℝ) / (comp G i).card = (univ.filter fun i => root G i = i).card := by
  first
  | exact @Econ.JacksonWolinsky.sum_inv_comp ..
  | (apply @Econ.JacksonWolinsky.sum_inv_comp <;> assumption)

theorem frozen_value_le_links {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    value G δ c ≤ δ ^ 2 * ∑ i, (reachCount G i : ℝ) -
      2 * (c + δ ^ 2 - δ) * G.edgeFinset.card := by
  first
  | exact @Econ.JacksonWolinsky.value_le_links ..
  | (apply @Econ.JacksonWolinsky.value_le_links <;> assumption)

theorem frozen_value_le_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h1 : δ - δ ^ 2 ≤ c)
    (h2 : c ≤ δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n) :
    value G δ c ≤ value (star o) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_le_star ..
  | (apply @Econ.JacksonWolinsky.value_le_star <;> assumption)

theorem frozen_value_lt_star_of_not_reachable {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : δ - δ ^ 2 ≤ c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    {i j : Fin n} (hij : ¬ G.Reachable i j) :
    value G δ c < value (star o) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_lt_star_of_not_reachable ..
  | (apply @Econ.JacksonWolinsky.value_lt_star_of_not_reachable <;> assumption)

theorem frozen_efficient_spanning_tree {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) :
    (∀ i j, G.Reachable i j) ∧ G.edgeFinset.card = n - 1 := by
  first
  | exact @Econ.JacksonWolinsky.efficient_spanning_tree ..
  | (apply @Econ.JacksonWolinsky.efficient_spanning_tree <;> assumption)

end JacksonWolinskyEfficiency

end Econ.Audit.BehavioralXLV
