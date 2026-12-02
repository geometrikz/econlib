/-
# Frozen statements: ergodic mean field equilibria

Headline statements of `Macro/MFG/Ergodic.lean`, copied verbatim after the
context-isolated adversarial review (record in
`Audit/REVIEW-mfg-ergodic.md`). Each statement is closed by the library
theorem. The definition pins guarantee only that the frozen statements unfold
to the same terms as the library's; `SA` and `marg` are pinned in
`Audit/Statements/MFGStationary`.
-/
module

public import EconLean.Macro.MFG.Ergodic

@[expose] public section

namespace Econ.ErgMFG.Audit

open Finset Econ Econ.StatMFG Econ.ErgMFG Econ.ErgMFG.ErgGame

section Main

variable {X A : Type*} [Fintype X] [Fintype A] (g : ErgGame X A)

theorem frozen_erg_Inv_eq : g.Inv =
    {ρ | ρ ∈ SA X A ∧ ∀ y, ∑ x, ∑ a, ρ (x, a) * g.P x a y = marg ρ y} := rfl

theorem frozen_erg_payoff_eq (m : X → ℝ) (ρ : X × A → ℝ) :
    g.payoff m ρ = ∑ p, ρ p * g.r m p.1 p.2 := rfl

theorem frozen_erg_isErgodicEq_iff (ρ : X × A → ℝ) :
    g.IsErgodicEq ρ ↔ ρ ∈ g.Inv ∧ ∀ σ ∈ g.Inv, g.payoff (marg ρ) σ ≤ g.payoff (marg ρ) ρ :=
  Iff.rfl

theorem frozen_erg_isSeparable_iff (c : X → A → ℝ) (f : (X → ℝ) → X → ℝ) :
    g.IsSeparable c f ↔ ∀ m x a, g.r m x a = c x a - f m x := Iff.rfl

omit [Fintype A] in
theorem frozen_erg_isStrictlyMonotone_iff (f : (X → ℝ) → X → ℝ) :
    IsStrictlyMonotone f ↔ ∀ m ∈ Distributions X, ∀ m' ∈ Distributions X, m ≠ m' →
      0 < ∑ x, (f m x - f m' x) * (m x - m' x) := Iff.rfl

theorem frozen_erg_exists_ergodicEq [Nonempty X] [Nonempty A] : ∃ ρ, g.IsErgodicEq ρ :=
  g.exists_ergodicEq

theorem frozen_erg_marg_unique {c : X → A → ℝ} {f : (X → ℝ) → X → ℝ} (hs : g.IsSeparable c f)
    (hf : IsStrictlyMonotone f) {ρ ρ' : X × A → ℝ} (h : g.IsErgodicEq ρ)
    (h' : g.IsErgodicEq ρ') : marg ρ = marg ρ' :=
  g.marg_unique hs hf h h'

end Main

section Example

theorem frozen_erg_congGame_P (x a y : Fin 2) : congGame.P x a y = if y = a then 1 else 0 := rfl
theorem frozen_erg_congGame_r (m : Fin 2 → ℝ) (x a : Fin 2) :
    congGame.r m x a = (if a = x then 0 else -(1 / 4)) - m x := rfl
theorem frozen_erg_congStay_eq (p : Fin 2 × Fin 2) :
    congStay p = if p.2 = p.1 then 1 / 2 else 0 := rfl
theorem frozen_erg_coordGame_P (x a y : Fin 2) :
    coordGame.P x a y = if y = a then 1 else 0 := rfl
theorem frozen_erg_coordGame_r (m : Fin 2 → ℝ) (x a : Fin 2) : coordGame.r m x a = m x := rfl
theorem frozen_erg_coordAt_def (i : Fin 2) (p : Fin 2 × Fin 2) :
    coordAt i p = if p = (i, i) then 1 else 0 := rfl

theorem frozen_erg_cong_separable :
    congGame.IsSeparable (fun x a => if a = x then 0 else -(1 / 4)) (fun m x => m x) :=
  cong_separable

theorem frozen_erg_cong_strictlyMonotone : ErgGame.IsStrictlyMonotone (X := Fin 2) (fun m x => m x) :=
  cong_strictlyMonotone

theorem frozen_erg_cong_isErgodicEq : congGame.IsErgodicEq congStay :=
  cong_isErgodicEq

theorem frozen_erg_cong_unique {ρ : Fin 2 × Fin 2 → ℝ} (h : congGame.IsErgodicEq ρ) :
    marg ρ = fun _ => 1 / 2 :=
  cong_unique h

theorem frozen_erg_coordAt_eq (i : Fin 2) : coordGame.IsErgodicEq (coordAt i) :=
  coordAt_eq i

theorem frozen_erg_coord_not_unique :
    ∃ ρ ρ', coordGame.IsErgodicEq ρ ∧ coordGame.IsErgodicEq ρ' ∧ marg ρ ≠ marg ρ' :=
  coord_not_unique

end Example

end Econ.ErgMFG.Audit
