/-
# Frozen statements: behavioral round 47

Headline statements of `Networks/JacksonWolinskyStar.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-47.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.JacksonWolinskyStar

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLVII

section JacksonWolinskyStar
open Econ.JacksonWolinsky SimpleGraph Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem frozen_utility_slack {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i j : Fin n} (hji : j ≠ i)
    (hn : ¬ G.Adj i j) (hr : G.Reachable i j) :
    utility G δ c i + (δ ^ 2 - pay G δ c i j) ≤
      (reachCount G i : ℝ) * δ ^ 2 - (G.degree i : ℝ) * (c + δ ^ 2 - δ) := by
  first
  | exact @Econ.JacksonWolinsky.utility_slack ..
  | (apply @Econ.JacksonWolinsky.utility_slack <;> assumption)

theorem frozen_efficient_common_neighbour {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) {i j : Fin n} (hij : i ≠ j) (hn : ¬ G.Adj i j) :
    ∃ w, G.Adj i w ∧ G.Adj w j := by
  first
  | exact @Econ.JacksonWolinsky.efficient_common_neighbour ..
  | (apply @Econ.JacksonWolinsky.efficient_common_neighbour <;> assumption)

theorem frozen_star_of_tree {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) (o₀ : Fin n)
    (hcn : ∀ i j, i ≠ j → ¬ G.Adj i j → ∃ w, G.Adj i w ∧ G.Adj w j) :
    ∃ o, G = star o := by
  first
  | exact @Econ.JacksonWolinsky.star_of_tree ..
  | (apply @Econ.JacksonWolinsky.star_of_tree <;> assumption)

theorem frozen_efficient_is_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) : ∃ o', G = star o' := by
  first
  | exact @Econ.JacksonWolinsky.efficient_is_star ..
  | (apply @Econ.JacksonWolinsky.efficient_is_star <;> assumption)

theorem frozen_efficient_iff_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (hn : 0 < n) :
    (∀ G' : SimpleGraph (Fin n), value G' δ c ≤ value G δ c) ↔ ∃ o, G = star o := by
  first
  | exact @Econ.JacksonWolinsky.efficient_iff_star ..
  | (apply @Econ.JacksonWolinsky.efficient_iff_star <;> assumption)

end JacksonWolinskyStar

end Econ.Audit.BehavioralXLVII
