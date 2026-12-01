/-
# Frozen statements: behavioral round 56

Headline statements of `Networks/CoAuthor.lean`,
copied verbatim after the adversarial review (2026-11-30, record in
`Audit/REVIEW-behavioral-56.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Networks.CoAuthor

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLVI

section CoAuthor
open Econ.CoAuthor Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem frozen_value_eq :
    value G = 2 * ∑ i, active G i + ∑ i, 1 / (G.degree i : ℝ) * nbrInv G i := by
  first
  | exact @Econ.CoAuthor.value_eq ..
  | (apply @Econ.CoAuthor.value_eq <;> assumption)

theorem frozen_value_le : value G ≤ 3 * Fintype.card V := by
  first
  | exact @Econ.CoAuthor.value_le ..
  | (apply @Econ.CoAuthor.value_le <;> assumption)

theorem frozen_value_eq_iff : value G = 3 * Fintype.card V ↔ ∀ i, G.degree i = 1 := by
  first
  | exact @Econ.CoAuthor.value_eq_iff ..
  | (apply @Econ.CoAuthor.value_eq_iff <;> assumption)

theorem frozen_efficient_iff
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], value H ≤ value G) ↔
      ∀ i, G.degree i = 1 := by
  first
  | exact @Econ.CoAuthor.efficient_iff ..
  | (apply @Econ.CoAuthor.efficient_iff <;> assumption)

theorem frozen_value_lt_of_odd (hodd : Odd (Fintype.card V)) : value G < 3 * Fintype.card V := by
  first
  | exact @Econ.CoAuthor.value_lt_of_odd ..
  | (apply @Econ.CoAuthor.value_lt_of_odd <;> assumption)

theorem frozen_pairs_degree (m : ℕ) (p : Fin m × Fin 2) : (pairs m).degree p = 1 := by
  first
  | exact @Econ.CoAuthor.pairs_degree ..
  | (apply @Econ.CoAuthor.pairs_degree <;> assumption)

theorem frozen_pairs_efficient (m : ℕ) (H : SimpleGraph (Fin m × Fin 2)) [DecidableRel H.Adj] :
    value H ≤ value (pairs m) := by
  first
  | exact @Econ.CoAuthor.pairs_efficient ..
  | (apply @Econ.CoAuthor.pairs_efficient <;> assumption)

theorem frozen_efficient_iff_of_fin_two (m : ℕ) (G : SimpleGraph (Fin m × Fin 2))
    [DecidableRel G.Adj] :
    (∀ (H : SimpleGraph (Fin m × Fin 2)) [DecidableRel H.Adj], value H ≤ value G) ↔
      ∀ i, G.degree i = 1 := by
  first
  | exact @Econ.CoAuthor.efficient_iff_of_fin_two ..
  | (apply @Econ.CoAuthor.efficient_iff_of_fin_two <;> assumption)

end CoAuthor

end Econ.Audit.BehavioralLVI
