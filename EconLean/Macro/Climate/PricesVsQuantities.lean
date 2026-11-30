/-
# Prices versus quantities (Weitzman)

Weitzman (1974), "Prices vs. Quantities", REStud; Hoel and Karp (2001);
applied to carbon taxes versus caps, e.g. Pizer (2002).

**Setting.** A regulator controls an activity level `q` (e.g. abatement).
Benefits are quadratic with slope of marginal benefit `−b < 0`:
`B(q) = b₁ q − (b/2) q²`; costs are quadratic with slope of marginal cost
`c > 0` and an additive cost shock `θ` the regulator does not observe:
`C(q, θ) = (c₁ + θ) q + (c/2) q²`. The shock has a finite distribution with
mean zero and variance `σ²` (`ShockDist`). Welfare is `W(q, θ) = B − C`.

* **Quantity instrument**: the regulator fixes `q` before `θ` is known.
* **Price instrument**: the regulator fixes a price `p`; firms, who know
  `θ`, set marginal cost equal to it, `c₁ + θ + c q = p`, so
  `q(θ) = (p − c₁ − θ)/c` (`firmResponse`).

**Results.**
* `best_quantity`: the optimal quantity is `q̂ = (b₁ − c₁)/(b + c)`, and it
  strictly beats any other fixed quantity in expectation.
* `best_price`: the optimal price is `p̃ = c₁ + c q̂`, and it strictly beats
  any other price in expectation.
* `weitzman`: the comparative advantage of prices is
  `Δ = E W(price) − E W(quantity) = σ² (c − b)/(2 c²)`, which is Weitzman's
  `σ² (B″ + C″)/(2 C″²)`.
* `prices_better_iff`: prices are strictly better **iff** marginal costs are
  steeper than marginal benefits (`b < c`); quantities iff `c < b`.

**Deviations.** Quadratic benefits and costs, additive cost shock only
(informally, an independent additive benefit shock would not change the
comparison; not formalized), finite shock distribution. The identities
`weitzman` and the two iffs hold for any `b`; the interpretation of `q̂`
and `p̃` as optima needs `b + c > 0` (`best_quantity`, `best_price` assume
`b, c > 0`).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace Weitzman

open Finset

/-- A finite mean-zero cost-shock distribution. -/
structure ShockDist (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  θ : ι → ℝ
  σ2 : ℝ
  hw : ∀ i, 0 ≤ w i
  hsum : ∑ i, w i = 1
  hmean : ∑ i, w i * θ i = 0
  hvar : ∑ i, w i * θ i ^ 2 = σ2

variable {ι : Type*} [Fintype ι]

/-- Welfare `B(q) − C(q, θ)`. -/
def W (b1 b c1 c q θ : ℝ) : ℝ := (b1 * q - b / 2 * q ^ 2) - ((c1 + θ) * q + c / 2 * q ^ 2)

/-- The firms' output under a price `p`. -/
def firmResponse (c1 c p θ : ℝ) : ℝ := (p - c1 - θ) / c

/-- Firms' response equates marginal cost to the price. -/
theorem firmResponse_mc {c1 c p θ : ℝ} (hc : 0 < c) :
    c1 + θ + c * firmResponse c1 c p θ = p := by
  unfold firmResponse; field_simp; ring

/-- Expected welfare from a fixed quantity. -/
def EWq (D : ShockDist ι) (b1 b c1 c q : ℝ) : ℝ := ∑ i, D.w i * W b1 b c1 c q (D.θ i)

/-- Expected welfare from a price. -/
def EWp (D : ShockDist ι) (b1 b c1 c p : ℝ) : ℝ :=
  ∑ i, D.w i * W b1 b c1 c (firmResponse c1 c p (D.θ i)) (D.θ i)

def qhat (b1 b c1 c : ℝ) : ℝ := (b1 - c1) / (b + c)

theorem EWq_eq (D : ShockDist ι) (b1 b c1 c q : ℝ) :
    EWq D b1 b c1 c q = (b1 - c1) * q - (b + c) / 2 * q ^ 2 := by
  unfold EWq W
  have : ∀ i, D.w i * ((b1 * q - b / 2 * q ^ 2) - ((c1 + D.θ i) * q + c / 2 * q ^ 2)) =
      ((b1 - c1) * q - (b + c) / 2 * q ^ 2) * D.w i - q * (D.w i * D.θ i) := by
    intro i; ring
  simp_rw [this, sum_sub_distrib, ← mul_sum, D.hsum, D.hmean]; ring

theorem EWp_eq (D : ShockDist ι) (b1 b c1 c p : ℝ) (hc : 0 < c) :
    EWp D b1 b c1 c p = (b1 - c1) * ((p - c1) / c) - (b + c) / 2 * ((p - c1) / c) ^ 2 +
      D.σ2 / c - (b + c) / 2 * (D.σ2 / c ^ 2) := by
  unfold EWp W firmResponse
  have hc' := hc.ne'
  have : ∀ i, D.w i * ((b1 * ((p - c1 - D.θ i) / c) - b / 2 * ((p - c1 - D.θ i) / c) ^ 2) -
      ((c1 + D.θ i) * ((p - c1 - D.θ i) / c) + c / 2 * ((p - c1 - D.θ i) / c) ^ 2)) =
      ((b1 - c1) * ((p - c1) / c) - (b + c) / 2 * ((p - c1) / c) ^ 2) * D.w i +
        (-(b1 - c1) / c - (p - c1) / c + (b + c) * (p - c1) / c ^ 2) * (D.w i * D.θ i) +
        (1 / c - (b + c) / (2 * c ^ 2)) * (D.w i * D.θ i ^ 2) := by
    intro i; field_simp; ring
  simp_rw [this, sum_add_distrib, ← mul_sum, D.hsum, D.hmean, D.hvar]
  field_simp; ring

/-- **The optimal quantity.** -/
theorem best_quantity (D : ShockDist ι) {b1 b c1 c : ℝ} (hb : 0 < b) (hc : 0 < c) {q : ℝ}
    (hq : q ≠ qhat b1 b c1 c) : EWq D b1 b c1 c q < EWq D b1 b c1 c (qhat b1 b c1 c) := by
  rw [EWq_eq, EWq_eq]
  have hbc : 0 < b + c := by linarith
  have key : (b1 - c1) * qhat b1 b c1 c - (b + c) / 2 * qhat b1 b c1 c ^ 2 -
      ((b1 - c1) * q - (b + c) / 2 * q ^ 2) = (b + c) / 2 * (q - qhat b1 b c1 c) ^ 2 := by
    unfold qhat; field_simp; ring
  have : 0 < (q - qhat b1 b c1 c) ^ 2 := by have := sub_ne_zero.2 hq; positivity
  nlinarith

/-- **The optimal price** `p̃ = c₁ + c q̂`. -/
theorem best_price (D : ShockDist ι) {b1 b c1 c : ℝ} (hb : 0 < b) (hc : 0 < c) {p : ℝ}
    (hp : p ≠ c1 + c * qhat b1 b c1 c) :
    EWp D b1 b c1 c p < EWp D b1 b c1 c (c1 + c * qhat b1 b c1 c) := by
  rw [EWp_eq D _ _ _ _ _ hc, EWp_eq D _ _ _ _ _ hc]
  have hbc : 0 < b + c := by linarith
  have hm : (c1 + c * qhat b1 b c1 c - c1) / c = qhat b1 b c1 c := by field_simp; ring
  rw [hm]
  set m := (p - c1) / c
  have hmq : m ≠ qhat b1 b c1 c := by
    intro h; apply hp; simp only [m] at h; field_simp at h; linarith
  have key : (b1 - c1) * qhat b1 b c1 c - (b + c) / 2 * qhat b1 b c1 c ^ 2 -
      ((b1 - c1) * m - (b + c) / 2 * m ^ 2) = (b + c) / 2 * (m - qhat b1 b c1 c) ^ 2 := by
    unfold qhat; field_simp; ring
  have : 0 < (m - qhat b1 b c1 c) ^ 2 := by have := sub_ne_zero.2 hmq; positivity
  nlinarith

/-- **Weitzman's formula** for the comparative advantage of prices. -/
theorem weitzman (D : ShockDist ι) {b1 b c1 c : ℝ} (hc : 0 < c) :
    EWp D b1 b c1 c (c1 + c * qhat b1 b c1 c) - EWq D b1 b c1 c (qhat b1 b c1 c) =
      D.σ2 * (c - b) / (2 * c ^ 2) := by
  rw [EWp_eq D _ _ _ _ _ hc, EWq_eq]
  have hm : (c1 + c * qhat b1 b c1 c - c1) / c = qhat b1 b c1 c := by field_simp; ring
  rw [hm]
  have := hc.ne'
  field_simp; ring

/-- **Prices beat quantities iff marginal costs are steeper than marginal benefits.** -/
theorem prices_better_iff (D : ShockDist ι) {b1 b c1 c : ℝ} (hc : 0 < c)
    (hσ : 0 < D.σ2) :
    EWq D b1 b c1 c (qhat b1 b c1 c) < EWp D b1 b c1 c (c1 + c * qhat b1 b c1 c) ↔ b < c := by
  rw [← sub_pos, weitzman D hc]
  have : 0 < 2 * c ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right this]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; exact mul_pos hσ (by linarith)

/-- **Quantities beat prices iff marginal benefits are steeper.** -/
theorem quantities_better_iff (D : ShockDist ι) {b1 b c1 c : ℝ} (hc : 0 < c)
    (hσ : 0 < D.σ2) :
    EWp D b1 b c1 c (c1 + c * qhat b1 b c1 c) < EWq D b1 b c1 c (qhat b1 b c1 c) ↔ c < b := by
  rw [← sub_neg, weitzman D hc]
  have : 0 < 2 * c ^ 2 := by positivity
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · by_contra h'; push Not at h'; nlinarith
  · intro h; right; exact ⟨mul_neg_of_pos_of_neg hσ (by linarith), this⟩

theorem σ2_nonneg (D : ShockDist ι) : 0 ≤ D.σ2 := by
  rw [← D.hvar]; exact sum_nonneg fun i _ => mul_nonneg (D.hw i) (sq_nonneg _)

end Weitzman
end Econ

end
