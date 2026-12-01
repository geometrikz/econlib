/-
# Frozen statements: behavioral round 71

Headline statements of `Behavioral/GranovetterThreshold.lean`,
copied verbatim after the adversarial review (2026-12-01, record in
`Audit/REVIEW-behavioral-71.md`). Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling (a stand-in for
`leanprover/comparator`). Do not edit a statement here without a new review.
-/
module

public import EconLean.Behavioral.GranovetterThreshold

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace Econ.Audit.BehavioralLXXI

section GranovetterThreshold
open Econ.Granovetter Finset
variable {I : Type*} [Fintype I]

theorem frozen_F_mono (θ : I → ℕ) : Monotone (F θ) := by
  first
  | exact @Econ.Granovetter.F_mono ..
  | (apply @Econ.Granovetter.F_mono <;> assumption)

theorem frozen_path_mono (θ : I → ℕ) : Monotone (path θ) := by
  first
  | exact @Econ.Granovetter.path_mono ..
  | (apply @Econ.Granovetter.path_mono <;> assumption)

theorem frozen_path_le (θ : I → ℕ) {m : ℕ} (hm : F θ m ≤ m) (t : ℕ) :
    path θ t ≤ m := by
  first
  | exact @Econ.Granovetter.path_le ..
  | (apply @Econ.Granovetter.path_le <;> assumption)

theorem frozen_equilibrium (θ : I → ℕ) :
    F θ (path θ (Fintype.card I)) = path θ (Fintype.card I) ∧
      ∀ m, F θ m ≤ m → path θ (Fintype.card I) ≤ m := by
  first
  | exact @Econ.Granovetter.equilibrium ..
  | (apply @Econ.Granovetter.equilibrium <;> assumption)

theorem frozen_uniform_all (n : ℕ) : path (uniform n) (Fintype.card (Fin n)) = n := by
  first
  | exact @Econ.Granovetter.uniform_all ..
  | (apply @Econ.Granovetter.uniform_all <;> assumption)

theorem frozen_uniform_perturb {n : ℕ} (hn : 3 ≤ n) :
    path (perturbed n) (Fintype.card (Fin n)) = 1 := by
  first
  | exact @Econ.Granovetter.uniform_perturb ..
  | (apply @Econ.Granovetter.uniform_perturb <;> assumption)

end GranovetterThreshold

end Econ.Audit.BehavioralLXXI
