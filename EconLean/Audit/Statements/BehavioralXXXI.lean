/-
# Frozen statements: behavioral round 31

Headline statements of `Networks/JacksonWolinsky.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-31.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.JacksonWolinsky

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralXXXI

section JacksonWolinsky
open Econ.JacksonWolinsky SimpleGraph Finset
variable {n : ℕ}

theorem frozen_reach_closed {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hS : ∀ a b, G.Adj a b → a ∈ S → b ∈ S) {a b : Fin n} (ha : a ∈ S)
    (h : G.Reachable a b) : b ∈ S := by
  first
  | exact @Econ.JacksonWolinsky.reach_closed ..
  | (apply @Econ.JacksonWolinsky.reach_closed <;> assumption)

theorem frozen_pay_two {G : SimpleGraph (Fin n)} {δ c : ℝ} {i j k : Fin n} (hij : i ≠ j)
    (hn : ¬ G.Adj i j) (h1 : G.Adj i k) (h2 : G.Adj k j) : pay G δ c i j = δ ^ 2 := by
  first
  | exact @Econ.JacksonWolinsky.pay_two ..
  | (apply @Econ.JacksonWolinsky.pay_two <;> assumption)

theorem frozen_value_top (δ c : ℝ) :
    value (⊤ : SimpleGraph (Fin n)) δ c = n * (((n : ℝ) - 1) * (δ - c)) := by
  first
  | exact @Econ.JacksonWolinsky.value_top ..
  | (apply @Econ.JacksonWolinsky.value_top <;> assumption)

theorem frozen_value_le_top {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : c ≤ δ - δ ^ 2)
    (G : SimpleGraph (Fin n)) : value G δ c ≤ value (⊤ : SimpleGraph (Fin n)) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_le_top ..
  | (apply @Econ.JacksonWolinsky.value_le_top <;> assumption)

theorem frozen_value_lt_top {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : c < δ - δ ^ 2)
    {G : SimpleGraph (Fin n)} (hG : G ≠ ⊤) : value G δ c < value (⊤ : SimpleGraph (Fin n)) δ c := by
  first
  | exact @Econ.JacksonWolinsky.value_lt_top ..
  | (apply @Econ.JacksonWolinsky.value_lt_top <;> assumption)

theorem frozen_value_cutTop (hn : 3 ≤ n) (δ c : ℝ) {i j : Fin n} (hij : i ≠ j) :
    value (cutTop i j) δ c = value (⊤ : SimpleGraph (Fin n)) δ c + 2 * (δ ^ 2 - δ + c) := by
  first
  | exact @Econ.JacksonWolinsky.value_cutTop ..
  | (apply @Econ.JacksonWolinsky.value_cutTop <;> assumption)

theorem frozen_top_efficient_iff (hn : 3 ≤ n) {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ G : SimpleGraph (Fin n), value G δ c ≤ value (⊤ : SimpleGraph (Fin n)) δ c) ↔ c ≤ δ - δ ^ 2 := by
  first
  | exact @Econ.JacksonWolinsky.top_efficient_iff ..
  | (apply @Econ.JacksonWolinsky.top_efficient_iff <;> assumption)

theorem frozen_top_stable_iff (hn : 3 ≤ n) {δ c : ℝ} :
    IsPairwiseStable (⊤ : SimpleGraph (Fin n)) δ c ↔ c ≤ δ - δ ^ 2 := by
  first
  | exact @Econ.JacksonWolinsky.top_stable_iff ..
  | (apply @Econ.JacksonWolinsky.top_stable_iff <;> assumption)

theorem frozen_utility_bot (δ c : ℝ) (i : Fin n) : utility (⊥ : SimpleGraph (Fin n)) δ c i = 0 := by
  first
  | exact @Econ.JacksonWolinsky.utility_bot ..
  | (apply @Econ.JacksonWolinsky.utility_bot <;> assumption)

theorem frozen_value_bot (δ c : ℝ) : value (⊥ : SimpleGraph (Fin n)) δ c = 0 := by
  first
  | exact @Econ.JacksonWolinsky.value_bot ..
  | (apply @Econ.JacksonWolinsky.value_bot <;> assumption)

theorem frozen_bot_stable_iff (hn : 2 ≤ n) {δ c : ℝ} :
    IsPairwiseStable (⊥ : SimpleGraph (Fin n)) δ c ↔ δ ≤ c := by
  first
  | exact @Econ.JacksonWolinsky.bot_stable_iff ..
  | (apply @Econ.JacksonWolinsky.bot_stable_iff <;> assumption)

theorem frozen_utility_star_center (δ c : ℝ) (o : Fin n) :
    utility (star o) δ c o = ((n : ℝ) - 1) * (δ - c) := by
  first
  | exact @Econ.JacksonWolinsky.utility_star_center ..
  | (apply @Econ.JacksonWolinsky.utility_star_center <;> assumption)

theorem frozen_utility_star_leaf (δ c : ℝ) {o l : Fin n} (hl : l ≠ o) :
    utility (star o) δ c l = (δ - c) + ((n : ℝ) - 2) * δ ^ 2 := by
  first
  | exact @Econ.JacksonWolinsky.utility_star_leaf ..
  | (apply @Econ.JacksonWolinsky.utility_star_leaf <;> assumption)

theorem frozen_value_star (δ c : ℝ) (o : Fin n) :
    value (star o) δ c = ((n : ℝ) - 1) * (2 * (δ - c) + ((n : ℝ) - 2) * δ ^ 2) := by
  first
  | exact @Econ.JacksonWolinsky.value_star ..
  | (apply @Econ.JacksonWolinsky.value_star <;> assumption)

theorem frozen_star_not_stable (hn : 2 ≤ n) {δ c : ℝ} (h : δ < c) (o : Fin n) :
    ¬ IsPairwiseStable (star o) δ c := by
  first
  | exact @Econ.JacksonWolinsky.star_not_stable ..
  | (apply @Econ.JacksonWolinsky.star_not_stable <;> assumption)

theorem frozen_star_stable {δ c : ℝ} (h1 : δ - δ ^ 2 ≤ c) (h2 : c ≤ δ) (o : Fin n) :
    IsPairwiseStable (star o) δ c := by
  first
  | exact @Econ.JacksonWolinsky.star_stable ..
  | (apply @Econ.JacksonWolinsky.star_stable <;> assumption)

theorem frozen_tension (hn : 3 ≤ n) {δ c : ℝ} (h1 : δ < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2)
    (o : Fin n) :
    IsPairwiseStable (⊥ : SimpleGraph (Fin n)) δ c ∧ ¬ IsPairwiseStable (star o) δ c ∧
      value (⊥ : SimpleGraph (Fin n)) δ c < value (star o) δ c := by
  first
  | exact @Econ.JacksonWolinsky.tension ..
  | (apply @Econ.JacksonWolinsky.tension <;> assumption)

theorem frozen_tension_example :
    IsPairwiseStable (⊥ : SimpleGraph (Fin 3)) (1 / 2) (9 / 16) ∧
      ¬ IsPairwiseStable (star (0 : Fin 3)) (1 / 2) (9 / 16) ∧
      value (⊥ : SimpleGraph (Fin 3)) (1 / 2) (9 / 16) < value (star (0 : Fin 3)) (1 / 2) (9 / 16) := by
  first
  | exact @Econ.JacksonWolinsky.tension_example ..
  | (apply @Econ.JacksonWolinsky.tension_example <;> assumption)

theorem frozen_star_stable_example : IsPairwiseStable (star (0 : Fin 3)) (1 / 2) (1 / 3) := by
  first
  | exact @Econ.JacksonWolinsky.star_stable_example ..
  | (apply @Econ.JacksonWolinsky.star_stable_example <;> assumption)

theorem frozen_top_unique_example (G : SimpleGraph (Fin 3)) (hG : G ≠ ⊤) :
    value G (1 / 2) (1 / 8) < value (⊤ : SimpleGraph (Fin 3)) (1 / 2) (1 / 8) := by
  first
  | exact @Econ.JacksonWolinsky.top_unique_example ..
  | (apply @Econ.JacksonWolinsky.top_unique_example <;> assumption)

end JacksonWolinsky

end Econ.Audit.BehavioralXXXI
