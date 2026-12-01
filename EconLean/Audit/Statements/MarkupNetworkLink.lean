/-
# Frozen statements: the markup network contains the hand-built examples

Headline statements of `Bridges/Networks/MarkupNetworkLink.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-werning-liquidity.md`, which covers batch B14). Each statement is
closed by the library theorem. The definition pins guarantee only that the
frozen statements unfold to the same terms as the library's; the
`MarkupNetwork` and `NetMarkups` definitions are pinned in their own frozen
files.
-/
module

public import EconLean.Bridges.Networks.MarkupNetworkLink

@[expose] public section

namespace Econ.Audit

open Matrix Finset Econ.ProdNetworks Econ.ProdNetworks.Network
open Real (log)

/-- Pins the horizontal network. -/
theorem frozen_mnl_defs {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) :
    (horizontal a ha h1).Ω = 0 ∧ (horizontal a ha h1).β = a := ⟨rfl, rfl⟩

theorem frozen_mnl_horizontal_logY {ι : Type*} [Fintype ι] [DecidableEq ι] {a A μ : ι → ℝ}
    (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i)
    {p S : ι → ℝ} {E : ℝ}
    (hp : (horizontal a (fun i => (ha i).le) h1).IsMarkupPrice μ A p)
    (h : (horizontal a (fun i => (ha i).le) h1).IsMarkupEq μ S E) :
    (horizontal a (fun i => (ha i).le) h1).logY p E = NetMarkups.logY a A μ :=
  Econ.ProdNetworks.Network.horizontal_logY ha h1 hA hμ hp h

theorem frozen_mnl_vertical_E {ω μ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ) {S : Fin 2 → ℝ} {E : ℝ}
    (h : (vertical ω hω0 hω1).IsMarkupEq (verticalMarkup μ) S E) : E = μ :=
  Econ.ProdNetworks.Network.vertical_E hω0 hω1 hμ1 h

theorem frozen_mnl_vertical_logY {ω μ A₁ A₂ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ)
    (hA₁ : 0 < A₁) {p S : Fin 2 → ℝ} {E : ℝ}
    (hp : (vertical ω hω0.le hω1).IsMarkupPrice (verticalMarkup μ) ![A₁, A₂] p)
    (h : (vertical ω hω0.le hω1).IsMarkupEq (verticalMarkup μ) S E) :
    (vertical ω hω0.le hω1).logY p E = NetMarkups.vLogY ω A₁ A₂ :=
  Econ.ProdNetworks.Network.vertical_logY hω0 hω1 hμ1 hA₁ hp h

theorem frozen_mnl_vertical_shares {ω μ A₁ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ) (hA₁ : 0 < A₁) :
    (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 0
        = NetMarkups.vSales1 ω A₁ / NetMarkups.vGDP ω A₁ μ ∧
      (vertical ω hω0 hω1).domar 0
        = NetMarkups.vSales1 ω A₁ / (NetMarkups.vLabor2 ω + NetMarkups.vSales1 ω A₁) :=
  Econ.ProdNetworks.Network.vertical_shares hω0 hω1 hμ1 hA₁

end Econ.Audit
