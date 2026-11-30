/-
# Frozen statements: rising choice sets, ordinal strategic complements, monopoly pricing

Headline statements of `Foundations/MonotoneCSJoint`, `Games/OrdinalSupermodular` and
`Partial/MonopolyCS`, copied after the adversarial review recorded in
`Audit/REVIEW-batch20.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Foundations.MonotoneCSJoint
public import EconLean.Games.OrdinalSupermodular
public import EconLean.Partial.MonopolyCS

@[expose] public section

namespace Econ.Audit

open Function Finset Econ

theorem frozen_milgrom_shannon_joint {X T : Type*} [LinearOrder X] [Preorder T]
    (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S S' : Finset X), StrongSetLE S S' → ∀ t t' : T, t ≤ t' →
        StrongSetLE (argmaxOn f t S) (argmaxOn f t' S') :=
  milgrom_shannon_joint f

theorem frozen_ordinal_greatest_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) :
    ∃ s, IsNash u s ∧ ∀ s', IsNash u s' → s' ≤ s :=
  ordinal_greatest_nash hu

theorem frozen_ordinal_least_nash {I : Type*} [DecidableEq I] [Fintype I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) :
    ∃ s, IsNash u s ∧ ∀ s', IsNash u s' → s ≤ s' :=
  ordinal_least_nash hu

theorem frozen_ordinal_nash_le_greatest_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {T : Type*} [Preorder T] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu' : HasOrdinalComplements (u τ')) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ) s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ') sbar ∧ ∀ s', IsNash (u τ') s' → s' ≤ sbar) : s ≤ sbar :=
  ordinal_nash_le_greatest_nash hu' hp hττ' hs hsbar

theorem frozen_ordinal_least_nash_le_nash {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → Type*} [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    {T : Type*} [Preorder T] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu : HasOrdinalComplements (u τ)) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ') s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ) sbar ∧ ∀ s', IsNash (u τ) s' → sbar ≤ s') : sbar ≤ s :=
  ordinal_least_nash_le_nash hu hp hττ' hs hsbar

theorem frozen_ordinalComplements_comp {I : Type*} [DecidableEq I] {S : I → Type*}
    [∀ i, LinearOrder (S i)] {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {φ : I → ℝ → ℝ} (hφ : ∀ i, StrictMono (φ i)) :
    HasOrdinalComplements fun i s => φ i (u i s) :=
  ordinalComplements_comp hu hφ

theorem frozen_monopoly_price_mono_cost {D : ℝ → ℝ} (hD : Antitone D) {S : Finset ℝ}
    (hS : S.Nonempty) {c c' : ℝ} (hc : c ≤ c') :
    (argmaxOn (monopolyProfitPC D) c S).max' (argmaxOn_nonempty _ c hS) ≤
        (argmaxOn (monopolyProfitPC D) c' S).max' (argmaxOn_nonempty _ c' hS) ∧
      (argmaxOn (monopolyProfitPC D) c S).min' (argmaxOn_nonempty _ c hS) ≤
        (argmaxOn (monopolyProfitPC D) c' S).min' (argmaxOn_nonempty _ c' hS) :=
  monopoly_price_mono_cost hD hS hc

end Econ.Audit
