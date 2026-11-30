/-
# Frozen statements: behavioral round 46

Headline statements of `Networks/JacksonWolinskyHighCost.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-46.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.JacksonWolinskyHighCost

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXLVI

section JacksonWolinskyHighCost
open Econ.JacksonWolinsky SimpleGraph Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem frozen_value_le_terms {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h1 : δ - δ ^ 2 ≤ c) :
    value G δ c ≤ ∑ i, (δ ^ 2 * (reachCount G i : ℝ) - 2 * (c + δ ^ 2 - δ) +
      2 * (c + δ ^ 2 - δ) / ((reachCount G i : ℝ) + 1)) := by
  first
  | exact @Econ.JacksonWolinsky.value_le_terms ..
  | (apply @Econ.JacksonWolinsky.value_le_terms <;> assumption)

theorem frozen_value_le_bot {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ + ((n : ℝ) - 2) * δ ^ 2 / 2 ≤ c) :
    value G δ c ≤ value (⊥ : SimpleGraph (Fin n)) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_le_bot ..
  | (apply @Econ.JacksonWolinsky.value_le_bot <;> assumption)

theorem frozen_value_lt_bot {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ + ((n : ℝ) - 2) * δ ^ 2 / 2 < c) (hG : G ≠ ⊥) :
    value G δ c < value (⊥ : SimpleGraph (Fin n)) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_lt_bot ..
  | (apply @Econ.JacksonWolinsky.value_lt_bot <;> assumption)

end JacksonWolinskyHighCost

end Econ.Audit.BehavioralXLVI
