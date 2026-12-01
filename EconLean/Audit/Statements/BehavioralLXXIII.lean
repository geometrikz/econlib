/-
# Frozen statements: behavioral round 73

Headline statements of `Networks/WeakTies.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-73.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.WeakTies

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXIII

section WeakTies
open Econ.WeakTies SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem frozen_local_bridge_weak (L : Labelling G) {a b : V} (hS : StrongTriadicClosureAt L a)
    (hb : IsLocalBridge G a b) (hc : ∃ c, c ≠ b ∧ L.strong a c) : ¬ L.strong a b := by
  first
  | exact @Econ.WeakTies.local_bridge_weak ..
  | (apply @Econ.WeakTies.local_bridge_weak <;> assumption)

theorem frozen_local_bridge_weak_of_two (L : Labelling G) {a b c₁ c₂ : V}
    (hS : StrongTriadicClosureAt L a) (h12 : c₁ ≠ c₂) (h1 : L.strong a c₁) (h2 : L.strong a c₂)
    (hb : IsLocalBridge G a b) : ¬ L.strong a b := by
  first
  | exact @Econ.WeakTies.local_bridge_weak_of_two ..
  | (apply @Econ.WeakTies.local_bridge_weak_of_two <;> assumption)

theorem frozen_two_needed :
    StrongTriadicClosure pairLabelling ∧ IsLocalBridge (⊤ : SimpleGraph (Fin 2)) 0 1 ∧
      pairLabelling.strong 0 1 := by
  first
  | exact @Econ.WeakTies.two_needed ..
  | (apply @Econ.WeakTies.two_needed <;> assumption)

theorem frozen_isLocalBridge_of_isBridge {a b : V} (hab : G.Adj a b) (h : G.IsBridge s(a, b)) :
    IsLocalBridge G a b := by
  first
  | exact @Econ.WeakTies.isLocalBridge_of_isBridge ..
  | (apply @Econ.WeakTies.isLocalBridge_of_isBridge <;> assumption)

theorem frozen_cycle_local_not_bridge :
    IsLocalBridge (cycleGraph 4) 0 1 ∧ ¬ (cycleGraph 4).IsBridge s(0, 1) := by
  first
  | exact @Econ.WeakTies.cycle_local_not_bridge ..
  | (apply @Econ.WeakTies.cycle_local_not_bridge <;> assumption)

end WeakTies

end Econ.Audit.BehavioralLXXIII
