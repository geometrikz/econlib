/-
# Frozen statements: Milgrom–Shannon monotone comparative statics, monotone extremal equilibria

Headline statements of `Foundations/MonotoneCS` and `Games/SupermodularCS`, copied after the
adversarial review recorded in `Audit/REVIEW-batch19.md`. Each is closed by the library theorem,
so if a library statement is ever weakened this file stops compiling. Do not edit a statement
here without a new review.
-/
module

public import EconLean.Foundations.MonotoneCS
public import EconLean.Games.SupermodularCS

@[expose] public section

namespace Econ.Audit

open Function Econ

theorem frozen_milgrom_shannon {X T : Type*} [LinearOrder X] [Preorder T] (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S : Finset X) (t t' : T), t ≤ t' → StrongSetLE (argmaxOn f t S) (argmaxOn f t' S) :=
  milgrom_shannon f

theorem frozen_singleCrossing_of_increasingDiff {X T : Type*} [LinearOrder X] [Preorder T]
    {f : X → T → ℝ} (h : IncreasingDiff f) : SingleCrossing f :=
  singleCrossing_of_increasingDiff h

theorem frozen_nash_le_greatest_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {T : Type*}
    [Preorder T] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu' : HasStrategicComplements (u τ')) (hp : HasParamComplements u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ) s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ') sbar ∧ ∀ s', IsNash (u τ') s' → s' ≤ sbar) : s ≤ sbar :=
  nash_le_greatest_nash hu' hp hττ' hs hsbar

theorem frozen_least_nash_le_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {T : Type*}
    [Preorder T] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu : HasStrategicComplements (u τ)) (hp : HasParamComplements u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ') s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ) sbar ∧ ∀ s', IsNash (u τ) s' → sbar ≤ s') : sbar ≤ s :=
  least_nash_le_nash hu hp hττ' hs hsbar

theorem frozen_exists_monotone_greatest_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {T : Type*} [Preorder T] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasStrategicComplements (u τ)) (hp : HasParamComplements u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → y ≤ sbar τ :=
  exists_monotone_greatest_nash hu hp

theorem frozen_exists_monotone_least_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {T : Type*} [Preorder T] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasStrategicComplements (u τ)) (hp : HasParamComplements u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → sbar τ ≤ y :=
  exists_monotone_least_nash hu hp

end Econ.Audit
