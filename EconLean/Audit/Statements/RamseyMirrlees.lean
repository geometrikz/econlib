/-
# Frozen statements: Ramsey versus Mirrlees (bridge B7)

Headline statements of `Bridges/PublicFinance/RamseyMirrlees.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-ramsey-mirrlees.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
-/
module

public import EconLean.Bridges.PublicFinance.RamseyMirrlees

@[expose] public section

namespace Econ.Audit

open Econ.RamseyMirrlees

/-- Pins the definitions. -/
theorem frozen_rm_defs {Θ X : Type*} (U : Θ → X → ℝ) (a : Θ → X) (M : Set X) (T : ℝ → ℝ)
    (τ L g : ℝ) (x : ℝ × ℝ) :
    (IsIC U a ↔ ∀ θ θ', U θ (a θ') ≤ U θ (a θ)) ∧
    (ImplementedBy U M a ↔ ∀ θ, a θ ∈ M ∧ ∀ x ∈ M, U θ x ≤ U θ (a θ)) ∧
    (x ∈ menuOf T ↔ x.1 ≤ x.2 - T x.2) ∧ (x ∈ linearMenu τ L ↔ x.1 ≤ (1 - τ) * x.2 + L) ∧
    util x = x.1 - x.2 ^ 2 / 2 ∧ (Feasible g x ↔ x.1 + g ≤ x.2) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩

section Abstract

variable {Θ X : Type*} (U : Θ → X → ℝ)

theorem frozen_rm_taxation_principle (a : Θ → X) : (∃ M, ImplementedBy U M a) ↔ IsIC U a :=
  taxation_principle U a

end Abstract

section Tax

variable {Θ : Type*} (U : Θ → ℝ × ℝ → ℝ)

theorem frozen_rm_linearMenu_eq (τ L : ℝ) : linearMenu τ L = menuOf (fun y => τ * y - L) :=
  linearMenu_eq τ L

theorem frozen_rm_isIC_of_linear {τ L : ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (linearMenu τ L) a) :
    IsIC U a :=
  isIC_of_linear U h

theorem frozen_rm_isIC_of_schedule {T : ℝ → ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (menuOf T) a) :
    IsIC U a :=
  isIC_of_schedule U h

theorem frozen_rm_cons_eq_of_income_eq (hmono : ∀ θ y, StrictMono fun c => U θ (c, y)) {a : Θ → ℝ × ℝ}
    (h : IsIC U a) {θ θ' : Θ} (hy : (a θ).2 = (a θ').2) : (a θ).1 = (a θ').1 :=
  cons_eq_of_income_eq U hmono h hy

theorem frozen_rm_taxation_principle_schedule (hmono : ∀ θ y, StrictMono fun c => U θ (c, y))
    {a : Θ → ℝ × ℝ} (hpun : ∀ y, ∃ cb, ∀ θ, U θ (cb, y) ≤ U θ (a θ)) (h : IsIC U a) :
    ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a :=
  taxation_principle_schedule U hmono hpun h

theorem frozen_rm_punishment_of_schedule {T : ℝ → ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (menuOf T) a) :
    ∀ y, ∃ cb, ∀ θ, U θ (cb, y) ≤ U θ (a θ) :=
  punishment_of_schedule U h

theorem frozen_rm_ramsey_subset_mirrlees :
    {a : Θ → ℝ × ℝ | ∃ τ L, ImplementedBy U (linearMenu τ L) a} ⊆
      {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a} ∧
    {a : Θ → ℝ × ℝ | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a} ⊆ {a | IsIC U a} :=
  ramsey_subset_mirrlees U

theorem frozen_rm_ramsey_mem_mirrlees (F : Set (Θ → ℝ × ℝ)) {τ L : ℝ}
    {a : Θ → ℝ × ℝ} (ha : ImplementedBy U (linearMenu τ L) a) (hF : a ∈ F) :
    a ∈ F ∧ (∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a) ∧ IsIC U a :=
  ramsey_mem_mirrlees U F ha hF

theorem frozen_rm_ramsey_value_le (W : (Θ → ℝ × ℝ) → ℝ) (F : Set (Θ → ℝ × ℝ))
    (hne : ∃ a ∈ F, ∃ τ L, ImplementedBy U (linearMenu τ L) a)
    (hB : BddAbove (W '' (F ∩ {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a}))) :
    sSup (W '' (F ∩ {a | ∃ τ L, ImplementedBy U (linearMenu τ L) a})) ≤
      sSup (W '' (F ∩ {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a})) :=
  ramsey_value_le U W F hne hB

end Tax

section Example

theorem frozen_rm_ramsey_allocation {τ : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) :
    a () = ((1 - τ) ^ 2, 1 - τ) :=
  ramsey_allocation h

theorem frozen_rm_ramsey_implemented (τ : ℝ) :
    ImplementedBy (fun _ => util) (linearMenu τ 0) (fun _ : Unit => ((1 - τ) ^ 2, 1 - τ)) :=
  ramsey_implemented τ

theorem frozen_rm_ramsey_feasible_iff (τ g : ℝ) : Feasible g ((1 - τ) ^ 2, 1 - τ) ↔ g ≤ τ * (1 - τ) :=
  ramsey_feasible_iff τ g

theorem frozen_rm_ramsey_exists (g : ℝ) :
    (∃ (τ : ℝ) (a : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (linearMenu τ 0) a ∧
      Feasible g (a ())) ↔ g ≤ 1 / 4 :=
  ramsey_exists g

theorem frozen_rm_ramsey_welfare_eq {τ : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) :
    util (a ()) = 1 / 2 - τ * (1 - τ) - τ ^ 2 / 2 :=
  ramsey_welfare_eq h

theorem frozen_rm_ramsey_welfare_le {τ g : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) (hF : Feasible g (a ())) :
    util (a ()) ≤ 1 / 2 - g - τ ^ 2 / 2 :=
  ramsey_welfare_le h hF

theorem frozen_rm_lumpSum_implemented (g : ℝ) :
    ImplementedBy (fun _ => util) (menuOf fun _ => g) (fun _ : Unit => (1 - g, 1)) ∧
      Feasible g (1 - g, 1) ∧ util (1 - g, 1) = 1 / 2 - g :=
  lumpSum_implemented g

theorem frozen_rm_linear_lumpSum (g : ℝ) :
    ImplementedBy (fun _ => util) (linearMenu 0 (-g)) (fun _ : Unit => (1 - g, 1)) :=
  linear_lumpSum g

theorem frozen_rm_mirrlees_gt_ramsey {g : ℝ} (hg : 0 < g) :
    ∃ (T : ℝ → ℝ) (b : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (menuOf T) b ∧
      Feasible g (b ()) ∧
      ∀ (τ : ℝ) (a : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (linearMenu τ 0) a →
        Feasible g (a ()) → util (a ()) + g ^ 2 / 2 ≤ util (b ()) :=
  mirrlees_gt_ramsey hg

end Example

end Econ.Audit
