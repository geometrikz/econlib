/-
# Frozen statements: greatest and least equilibria on complete lattices

Headline statements of `Games/NashTarski`, copied after the adversarial review recorded in
`Audit/REVIEW-batch43.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.NashTarski

@[expose] public section

namespace Econ.Audit

open Econ

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLattice (S i)]

theorem frozen_b43_bestResponse_inf_sup {u : I → (∀ j, S j) → ℝ} {i : I}
    (hq : QuasiSupermodular (ownPayoff u i)) (hs : SingleCrossingOn (ownPayoff u i))
    {s s' : ∀ j, S j} (h : s ≤ s') {a b : S i} (ha : IsBestResponse u i s a)
    (hb : IsBestResponse u i s' b) :
    IsBestResponse u i s (a ⊓ b) ∧ IsBestResponse u i s' (a ⊔ b) :=
  bestResponse_inf_sup hq hs h ha hb

theorem frozen_b43_exists_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) : ∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x :=
  exists_greatest_nash hq hs hg

theorem frozen_b43_exists_least_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) : ∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y :=
  exists_least_nash hq hs hl

theorem frozen_b43_exists_greatest_least_nash_finite [∀ i, Finite (S i)]
    {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) :
    (∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x) ∧ ∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y :=
  exists_greatest_least_nash_finite hq hs

theorem frozen_b43_nash_le_greatest_nash {u u' : I → (∀ j, S j) → ℝ}
    (hq' : ∀ i, QuasiSupermodular (ownPayoff u' i)) (hs' : ∀ i, SingleCrossingOn (ownPayoff u' i))
    (hg' : HasGreatestBR u')
    (hup : ∀ i s a b, IsBestResponse u i s a → IsBestResponse u' i s b →
      IsBestResponse u' i s (a ⊔ b))
    {x x' : ∀ j, S j} (hx : IsNash u x) (hgr : ∀ y, IsNash u' y → y ≤ x') : x ≤ x' :=
  nash_le_of_bestResponse_up hq' hs' hg' hup hx hgr

theorem frozen_b43_nash_le_greatest_nash_param {Θ : Type*} [Preorder Θ]
    {u : Θ → I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (paramPayoff u i)) (hs : ∀ i, SingleCrossingOn (paramPayoff u i))
    {θ θ' : Θ} (h : θ ≤ θ') (hg' : HasGreatestBR (u θ')) {x x' : ∀ j, S j}
    (hx : IsNash (u θ) x) (hgr : ∀ y, IsNash (u θ') y → y ≤ x') : x ≤ x' :=
  nash_le_greatest_nash_param hq hs h hg' hx hgr

end Econ.Audit
