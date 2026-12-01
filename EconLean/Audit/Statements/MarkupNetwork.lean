/-
# Frozen statements: markups in production networks (cost-based Domar weights)

Headline statements of `Bridges/Networks/MarkupNetwork.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-markup-network.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
The definition pins guarantee only that the frozen statements unfold to the
same terms as the library's.
-/
module

public import EconLean.Bridges.Networks.MarkupNetwork

@[expose] public section

namespace Econ.Audit

open Matrix Finset Real Econ.ProdNetworks Econ.ProdNetworks.Network

variable {n : Type*} [Fintype n] [DecidableEq n] (N : Network n)

/-- Pins the definitions. -/
theorem frozen_mkn_defs (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (z π S : n → ℝ) (E : ℝ) (i j : n) :
    (N.withMarkups μ hμ).Ω i j = N.Ω i j / μ i ∧ (N.withMarkups μ hμ).β = N.β ∧
    N.revDomar μ hμ = (N.withMarkups μ hμ).domar ∧
    N.laborShare μ hμ = ∑ i, N.α i * N.revDomar μ hμ i / μ i ∧
    (N.IsMarkupPrice μ z π ↔ ∀ i, π i = log (μ i) - log (z i) + N.k i + ∑ j, N.Ω i j * π j) ∧
    (N.IsMarkupEq μ S E ↔ (∀ i, S i = N.β i * E + ∑ j, N.Ω j i / μ j * S j) ∧
      ∑ i, N.α i * S i / μ i = 1) ∧
    N.logY π E = N.logGDP π + log E :=
  ⟨rfl, rfl, rfl, rfl, Iff.rfl, ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩, rfl⟩

/-- Pins the `ProductionNetworks` definitions used here. -/
theorem frozen_mkn_pn_defs (π z : n → ℝ) (i : n) :
    (N.IsPriceSystem z π ↔ ∀ i, π i = -log (z i) + N.k i + ∑ j, N.Ω i j * π j) ∧
    N.α i = 1 - ∑ j, N.Ω i j ∧
    N.k i = -(N.α i * log (N.α i)) - ∑ j, N.Ω i j * log (N.Ω i j) ∧
    N.L = (1 - N.Ω)⁻¹ ∧ N.domar = N.β ᵥ* N.L ∧
    N.logGDP π = ∑ i, N.β i * log (N.β i) - ∑ i, N.β i * π i :=
  ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pins the vertical example. -/
theorem frozen_mkn_vertical_defs (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) (μ : ℝ) (i j : Fin 2) :
    (vertical ω hω0 hω1).Ω i j = (if i = 1 ∧ j = 0 then ω else 0) ∧
    (vertical ω hω0 hω1).β i = (if i = 1 then 1 else 0) ∧
    verticalMarkup μ i = (if i = 1 then μ else 1) := ⟨rfl, rfl, rfl⟩

omit [DecidableEq n] in
theorem frozen_mkn_withMarkups_Ω (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i j : n) :
    (N.withMarkups μ hμ).Ω i j = N.Ω i j / μ i :=
  Econ.ProdNetworks.Network.withMarkups_Ω N μ hμ i j

omit [DecidableEq n] in
theorem frozen_mkn_isMarkupPrice_iff {μ z π : n → ℝ} (hz : ∀ i, 0 < z i) (hμ : ∀ i, 0 < μ i) :
    N.IsMarkupPrice μ z π ↔ N.IsPriceSystem (fun i => z i / μ i) π :=
  Econ.ProdNetworks.Network.isMarkupPrice_iff N hz hμ

theorem frozen_mkn_existsUnique_markupPrice {μ z : n → ℝ} (hz : ∀ i, 0 < z i) (hμ : ∀ i, 0 < μ i) :
    ∃! π, N.IsMarkupPrice μ z π :=
  Econ.ProdNetworks.Network.existsUnique_markupPrice N hz hμ

omit [DecidableEq n] in
theorem frozen_mkn_nonneg_of_eq_add (M : Network n) {S f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hS : ∀ i, S i = f i + ∑ j, M.Ω j i * S j) (i : n) : 0 ≤ S i :=
  Econ.ProdNetworks.Network.nonneg_of_eq_add M hf hS i

theorem frozen_mkn_revDomar_nonneg (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i : n) : 0 ≤ N.revDomar μ hμ i :=
  Econ.ProdNetworks.Network.revDomar_nonneg N μ hμ i

theorem frozen_mkn_laborShare_pos (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : 0 < N.laborShare μ hμ :=
  Econ.ProdNetworks.Network.laborShare_pos N μ hμ

theorem frozen_mkn_markupEq_iff (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (S : n → ℝ) (E : ℝ) :
    N.IsMarkupEq μ S E ↔
      (S = fun i => E * N.revDomar μ hμ i) ∧ E = 1 / N.laborShare μ hμ :=
  Econ.ProdNetworks.Network.markupEq_iff N μ hμ S E

theorem frozen_mkn_existsUnique_markupEq (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) :
    ∃! p : (n → ℝ) × ℝ, N.IsMarkupEq μ p.1 p.2 :=
  Econ.ProdNetworks.Network.existsUnique_markupEq N μ hμ

theorem frozen_mkn_salesShare_eq {μ : n → ℝ} (hμ : ∀ i, 1 ≤ μ i) {S : n → ℝ} {E : ℝ}
    (h : N.IsMarkupEq μ S E) (i : n) : S i / E = N.revDomar μ hμ i :=
  Econ.ProdNetworks.Network.salesShare_eq N hμ h i

omit [DecidableEq n] in
theorem frozen_mkn_income_eq {μ S : n → ℝ} {E : ℝ} (hμ : ∀ i, 1 ≤ μ i) (h : N.IsMarkupEq μ S E) :
    E = 1 + ∑ i, (1 - 1 / μ i) * S i :=
  Econ.ProdNetworks.Network.income_eq N hμ h

theorem frozen_mkn_laborShare_le_one (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : N.laborShare μ hμ ≤ 1 :=
  Econ.ProdNetworks.Network.laborShare_le_one N μ hμ

theorem frozen_mkn_logY_change {μ μ' z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hμ' : ∀ i, 1 ≤ μ' i) (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ' z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ' S' E') :
    N.logY π' E' - N.logY π E =
      ∑ i, N.domar i * ((log (z' i) - log (μ' i)) - (log (z i) - log (μ i))) -
        (log (N.laborShare μ' hμ') - log (N.laborShare μ hμ)) :=
  Econ.ProdNetworks.Network.logY_change N hμ hμ' hz hz' hπ hπ' h h'

theorem frozen_mkn_hulten_cost_based {μ z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ S' E') :
    N.logY π' E' - N.logY π E = ∑ i, N.domar i * (log (z' i) - log (z i)) :=
  Econ.ProdNetworks.Network.hulten_cost_based N hμ hz hz' hπ hπ' h h'

theorem frozen_mkn_revDomar_le_domar (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i : n) :
    N.revDomar μ hμ i ≤ N.domar i :=
  Econ.ProdNetworks.Network.revDomar_le_domar N μ hμ i

theorem frozen_mkn_revDomar_lt_domar (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) {i j : n} (hμj : 1 < μ j)
    (hΩ : 0 < N.Ω j i) (hd : 0 < N.domar j) : N.revDomar μ hμ i < N.domar i :=
  Econ.ProdNetworks.Network.revDomar_lt_domar N μ hμ hμj hΩ hd

theorem frozen_mkn_hulten_sales_fails {μ z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i) {i : n} (hzi : ∀ j, j ≠ i → z' j = z j)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ S' E') :
    N.logY π' E' - N.logY π E = N.domar i * (log (z' i) - log (z i)) ∧
      (N.revDomar μ hμ i ≠ N.domar i → z' i ≠ z i →
        N.logY π' E' - N.logY π E ≠ N.revDomar μ hμ i * (log (z' i) - log (z i))) :=
  Econ.ProdNetworks.Network.hulten_sales_fails N hμ hz hz' hzi hπ hπ' h h'

theorem frozen_mkn_revDomar_one : N.revDomar (fun _ => 1) (fun _ => le_rfl) = N.domar :=
  Econ.ProdNetworks.Network.revDomar_one N

theorem frozen_mkn_one_le_verticalMarkup {μ : ℝ} (hμ1 : 1 ≤ μ) (i : Fin 2) : 1 ≤ verticalMarkup μ i :=
  Econ.ProdNetworks.Network.one_le_verticalMarkup hμ1 i

theorem frozen_mkn_vertical_weights (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) (μ : ℝ) (hμ1 : 1 ≤ μ) :
    (vertical ω hω0 hω1).domar 0 = ω ∧ (vertical ω hω0 hω1).domar 1 = 1 ∧
      (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 0 = ω / μ ∧
      (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 1 = 1 ∧
      (vertical ω hω0 hω1).laborShare (verticalMarkup μ) (one_le_verticalMarkup hμ1) = 1 / μ ∧
      (0 < ω → 1 < μ → (vertical ω hω0 hω1).revDomar (verticalMarkup μ)
        (one_le_verticalMarkup hμ1) 0 < (vertical ω hω0 hω1).domar 0) :=
  Econ.ProdNetworks.Network.vertical_weights ω hω0 hω1 μ hμ1

end Econ.Audit
