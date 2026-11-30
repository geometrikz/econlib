/-
# Frozen statements: behavioral round 44

Headline statements of `Networks/JacksonWolinskyUnique.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-44.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.JacksonWolinskyUnique

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLIV

section JacksonWolinskyUnique
open Econ.JacksonWolinsky SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

theorem frozen_benefit_mono {G G' : SimpleGraph (Fin n)} (h : G ≤ G') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (i j : Fin n) : benefit G δ i j ≤ benefit G' δ i j := by
  first
  | exact @Econ.JacksonWolinsky.benefit_mono ..
  | (apply @Econ.JacksonWolinsky.benefit_mono <;> assumption)

theorem frozen_utility_add_ge {G : SimpleGraph (Fin n)} {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (hn : ¬ G.Adj i j) :
    utility G δ c i + (δ - δ ^ 2 - c) ≤ utility (G ⊔ edge i j) δ c i := by
  first
  | exact @Econ.JacksonWolinsky.utility_add_ge ..
  | (apply @Econ.JacksonWolinsky.utility_add_ge <;> assumption)

theorem frozen_stable_iff_top (hn : 3 ≤ n) {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : c < δ - δ ^ 2) (G : SimpleGraph (Fin n)) :
    IsPairwiseStable G δ c ↔ G = ⊤ := by
  first
  | exact @Econ.JacksonWolinsky.stable_iff_top ..
  | (apply @Econ.JacksonWolinsky.stable_iff_top <;> assumption)

theorem frozen_leaf_gain {G : SimpleGraph (Fin n)} {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ < c) {i j : Fin n} (hij : G.Adj i j) (hi : ∀ w, G.Adj i w → w = j) :
    utility G δ c j < utility (G.deleteEdges {s(j, i)}) δ c j := by
  first
  | exact @Econ.JacksonWolinsky.leaf_gain ..
  | (apply @Econ.JacksonWolinsky.leaf_gain <;> assumption)

theorem frozen_stable_degree_ne_one {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : δ < c)
    {G : SimpleGraph (Fin n)} (hs : IsPairwiseStable G δ c) (i : Fin n) :
    G.degree i ≠ 1 := by
  first
  | exact @Econ.JacksonWolinsky.stable_degree_ne_one ..
  | (apply @Econ.JacksonWolinsky.stable_degree_ne_one <;> assumption)

end JacksonWolinskyUnique

end Econ.Audit.BehavioralXLIV
