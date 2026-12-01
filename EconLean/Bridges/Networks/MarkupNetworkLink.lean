/-
# The markup network contains the two hand-built markup examples

Baqaee–Farhi (2020), "Productivity and Misallocation in General Equilibrium",
QJE 135(1).

`Bridges/Networks/Markups` built two markup economies by hand: a horizontal
economy (Cobb–Douglas final good over sectors that use only labour) and a
vertical chain (upstream sector `1` sells to downstream sector `2`, which sells
to the household). `Bridges/Networks/MarkupNetwork` treats any Cobb–Douglas
production network with markups. This file proves that the network results,
specialised to these two networks, give exactly the hand-built equilibria.

**Results.**
* `horizontal_logY`: in the network `horizontal a` (no intermediate inputs,
  household shares `a`), equilibrium log real GDP with productivities `A` and
  markups `μ` equals `NetMarkups.logY a A μ`, for every equilibrium price
  vector and every equilibrium `(S, E)`.
* `vertical_E`: in the network `vertical ω` with markup `μ` downstream,
  equilibrium nominal GDP is `μ` (wage `1` and one unit of labour, so labour
  income is `1`), as in `NetMarkups.vGDP`.
* `vertical_logY`: equilibrium log real GDP equals `NetMarkups.vLogY ω A₁ A₂`
  (with `0 < ω < 1`). The markup `μ` raises the downstream price and nominal
  GDP by the same factor, so it cancels.
* `vertical_shares`: the network's sales and cost-based Domar weights of the
  upstream sector equal the hand-built shares `vSales1 / vGDP` and
  `vSales1 / (vLabor2 + vSales1)`.

**Scope.** Sectors are indexed differently: the hand-built vertical economy's
sectors `1, 2` are the network's `0, 1`. `NetMarkups` derives its closed forms
from its own equilibrium definitions (`IsVEq`, `IsHEq`); here we compare
values, not the two equilibrium definitions. The horizontal link allows any
positive markups (including subsidies, `μ < 1`); the vertical link uses
`μ ≥ 1`, as the network results do.
-/
module

public import EconLean.Bridges.Networks.MarkupNetwork
public import EconLean.Bridges.Networks.Markups

@[expose] public section

namespace Econ
namespace ProdNetworks
namespace Network

open Matrix Finset Real

/-- The **horizontal economy** as a network: no intermediate inputs, household
expenditure shares `a`. -/
def horizontal {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) : Network ι where
  Ω := 0
  β := a
  hΩ _ _ := le_rfl
  hrow _ := by simp
  hβ := ha
  sum_β := h1

/-- **Horizontal link.** Equilibrium log real GDP of the horizontal network
equals the hand-built `NetMarkups.logY a A μ`. -/
theorem horizontal_logY {ι : Type*} [Fintype ι] [DecidableEq ι] {a A μ : ι → ℝ}
    (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i)
    {p S : ι → ℝ} {E : ℝ}
    (hp : (horizontal a (fun i => (ha i).le) h1).IsMarkupPrice μ A p)
    (h : (horizontal a (fun i => (ha i).le) h1).IsMarkupEq μ S E) :
    (horizontal a (fun i => (ha i).le) h1).logY p E = NetMarkups.logY a A μ := by
  set N := horizontal a (fun i => (ha i).le) h1
  have hα : ∀ i, N.α i = 1 := fun i => by simp [N, α, horizontal]
  have hk : ∀ i, N.k i = 0 := fun i => by rw [k, hα]; simp [N, horizontal]
  have hpi : ∀ i, p i = log (μ i) - log (A i) := fun i => by
    have := hp i
    rw [hk] at this
    simpa [N, horizontal] using this
  have hS : ∀ i, S i = a i * E := fun i => by
    have := h.goods i
    simp only [N, horizontal, Matrix.zero_apply, zero_div, zero_mul, sum_const_zero,
      add_zero] at this
    exact this
  have hD : 0 < ∑ j, a j / μ j := by
    have : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at h1
    exact sum_pos (fun j _ => div_pos (ha j) (hμ j)) univ_nonempty
  have hE : E * ∑ j, a j / μ j = 1 := by
    have := h.labor
    simp only [hα, one_mul, hS] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hE' : log E = -log (∑ j, a j / μ j) := by
    rw [eq_div_of_mul_eq hD.ne' hE, log_div one_ne_zero hD.ne', log_one, zero_sub]
  rw [logY, hE', logGDP]
  simp only [N, horizontal, hpi]
  unfold NetMarkups.logY NetMarkups.labor
  have hlog : ∀ i, log (A i * (a i / μ i / ∑ j, a j / μ j))
      = log (A i) + log (a i) - log (μ i) - log (∑ j, a j / μ j) := fun i => by
    rw [log_mul (hA i).ne' (div_pos (div_pos (ha i) (hμ i)) hD).ne',
      log_div (div_pos (ha i) (hμ i)).ne' hD.ne', log_div (ha i).ne' (hμ i).ne']
    ring
  simp only [hlog, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, h1]
  ring

/-- **Vertical economy: nominal GDP is the markup** (wage `1` and one unit of
labour, so labour income is `1`), as in `NetMarkups.vGDP`. -/
theorem vertical_E {ω μ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ) {S : Fin 2 → ℝ} {E : ℝ}
    (h : (vertical ω hω0 hω1).IsMarkupEq (verticalMarkup μ) S E) : E = μ := by
  have hinc := (vertical ω hω0 hω1).income_eq (one_le_verticalMarkup hμ1) h
  have hg := h.goods 1
  simp [vertical, verticalMarkup, Fin.sum_univ_two] at hg hinc
  rw [hg] at hinc
  have hμ0 : μ ≠ 0 := by linarith
  field_simp at hinc
  linarith

/-- **Vertical link.** Equilibrium log real GDP of the vertical network with
markup `μ` downstream equals the hand-built `NetMarkups.vLogY ω A₁ A₂`. -/
theorem vertical_logY {ω μ A₁ A₂ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ)
    (hA₁ : 0 < A₁) {p S : Fin 2 → ℝ} {E : ℝ}
    (hp : (vertical ω hω0.le hω1).IsMarkupPrice (verticalMarkup μ) ![A₁, A₂] p)
    (h : (vertical ω hω0.le hω1).IsMarkupEq (verticalMarkup μ) S E) :
    (vertical ω hω0.le hω1).logY p E = NetMarkups.vLogY ω A₁ A₂ := by
  have hE := vertical_E hω0.le hω1 hμ1 h
  have h0 := hp 0
  have h1 := hp 1
  simp [vertical, verticalMarkup, k, α] at h0 h1
  rw [logY, logGDP, hE]
  simp [vertical]
  unfold NetMarkups.vLogY NetMarkups.vLabor1 NetMarkups.vLabor2
  rw [log_mul hA₁.ne' hω0.ne', h1, h0]
  ring

/-- **Vertical link, weights.** The network's sales and cost-based Domar
weights of the upstream sector are the hand-built shares. -/
theorem vertical_shares {ω μ A₁ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ) (hA₁ : 0 < A₁) :
    (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 0
        = NetMarkups.vSales1 ω A₁ / NetMarkups.vGDP ω A₁ μ ∧
      (vertical ω hω0 hω1).domar 0
        = NetMarkups.vSales1 ω A₁ / (NetMarkups.vLabor2 ω + NetMarkups.vSales1 ω A₁) := by
  obtain ⟨hd, -, hr, -⟩ := vertical_weights ω hω0 hω1 μ hμ1
  rw [hr, hd, NetMarkups.vSalesShare1 hA₁ (by linarith), NetMarkups.vCostShare1 hA₁]
  exact ⟨rfl, rfl⟩

end Network
end ProdNetworks
end Econ
