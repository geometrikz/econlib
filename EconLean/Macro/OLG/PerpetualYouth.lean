/-
# Perpetual youth: finite horizons and the failure of Ricardian equivalence

Yaari (1965); Blanchard (1985), "Debt, Deficits, and Finite Horizons", JPE;
Blanchard and Fischer, *Lectures on Macroeconomics*, §3.3 (discrete-time
version).

**Setting.** Each period an agent survives with probability `φ ∈ (0, 1]`,
and a cohort of mass `1 − φ` is born, so population is constant. Perfect
annuity markets pay survivors the gross return `R/φ`. With log utility and
discount factor `β`, an agent's consumption grows at `βR` (the survival
probability cancels between the effective discount `βφ` and the annuity
return `R/φ`). Human wealth is income discounted at `R/φ`.

**Results.**
* `consumption_rule`: a consumption path growing at `βR` exhausts total
  wealth `W` (present value at `R/φ`) iff `c₀ = (1 − βφ) W`;
  `mpc_strictAnti`: the marginal propensity to consume out of wealth rises
  as horizons shorten (as `φ` falls).
* **Blanchard's non-neutrality.** A tax cut `Δ` today, repaid with interest
  `R^T Δ` at date `T` by everyone then alive, satisfies the government's
  budget at `R` (its present value at `R` is zero; not formalized) but
  changes the human wealth of those alive today by `Δ (1 − φ^T)` (`wealth_effect`): part of the repayment falls on
  agents not yet born. (`wealthChange` encodes the incidence directly: with
  population normalized to 1 the per-capita tax at `T` is the whole debt
  `R^T Δ`, paid by everyone alive then, and a date-0 agent discounts it at
  `R/φ`.) `ricardian_iff`: the effect vanishes iff `φ = 1`
  (infinite horizons). `consumption_rises`: with `φ < 1` consumption today
  rises by `(1 − βφ) Δ (1 − φ^T) > 0` (`consumption_change`);
  `wealth_effect_strictMono`: the
  longer the delay, the larger the effect.
* `agg_euler`: given the aggregate laws (`AggPath`: the consumption rule,
  per-capita human wealth `H_t = Y_t + (φ/R) H_{t+1}`, and assets
  accumulating at `R` because survivors earn `R/φ` and newborns hold no
  assets), per-capita consumption satisfies
  `C_{t+1} = βR C_t − (1 − βφ)(1 − φ)/φ · A_{t+1}`: generational turnover
  subtracts a term in aggregate assets. `agg_euler_infinite`: with `φ = 1`
  it reduces to the representative-agent Euler equation.
* `steady_assets`: in a steady state with `φ < 1`,
  `A* = φ (βR − 1) C* / ((1 − βφ)(1 − φ))`; in particular `βR = 1` forces
  `A* = 0` (`steady_assets_zero`, and `constant_path_assets` for a constant
  `AggPath`), unlike the infinite-horizon case.

**Deviations.** Deterministic, age-independent income; population
normalized to 1; the individual consumption rule is derived from the Euler
path and the budget, not from a full optimization argument; lump-sum taxes
levied equally on everyone alive. The aggregate laws in `AggPath` are
assumed rather than derived from a cohort-indexed sum, and the recursion for
`H` carries no transversality condition (so `agg_euler` holds for any
solution of it).
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace PerpetualYouth

open Finset

/-- **Consumption out of wealth**: a path `c₀ (βR)^k` has present value
`W` at the annuity rate `R/φ` iff `c₀ = (1 − βφ) W`. -/
theorem consumption_rule {β R φ c0 W : ℝ} (hR : 0 < R) (hβφ0 : 0 < β * φ) (hβφ1 : β * φ < 1) :
    HasSum (fun k : ℕ => (φ / R) ^ k * (c0 * (β * R) ^ k)) W ↔ c0 = (1 - β * φ) * W := by
  have e : (fun k : ℕ => (φ / R) ^ k * (c0 * (β * R) ^ k)) = fun k => c0 * (β * φ) ^ k := by
    funext k; rw [← mul_assoc, mul_comm ((φ / R) ^ k), mul_assoc, ← mul_pow]
    congr 2; field_simp
  rw [e]
  have hs : HasSum (fun k : ℕ => c0 * (β * φ) ^ k) (c0 * (1 - β * φ)⁻¹) :=
    (hasSum_geometric_of_lt_one hβφ0.le hβφ1).mul_left c0
  have hne : 1 - β * φ ≠ 0 := by linarith
  constructor
  · intro h
    rw [h.unique hs]; field_simp
  · intro h
    convert hs using 1; rw [h]; field_simp

/-- **Shorter horizons, higher MPC**: `1 − βφ` falls with `φ`. -/
theorem mpc_strictAnti {β : ℝ} (hβ : 0 < β) : StrictAnti fun φ : ℝ => 1 - β * φ := by
  intro x y h; simp only; nlinarith

/-- Change in the human wealth of agents alive at date 0 from a tax cut `Δ`
today and a tax increase `R^T Δ` at date `T`, discounted at `R/φ`. -/
def wealthChange (φ R Δ : ℝ) (T : ℕ) : ℝ := Δ - (φ / R) ^ T * (R ^ T * Δ)

/-- **The wealth effect** `Δ (1 − φ^T)`. -/
theorem wealth_effect {φ R Δ : ℝ} (hR : 0 < R) (T : ℕ) :
    wealthChange φ R Δ T = Δ * (1 - φ ^ T) := by
  unfold wealthChange
  rw [div_pow]
  have : R ^ T ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

/-- **Ricardian equivalence holds iff horizons are infinite.** -/
theorem ricardian_iff {φ R Δ : ℝ} (hR : 0 < R) (hφ0 : 0 < φ) (hΔ : Δ ≠ 0)
    {T : ℕ} (hT : 0 < T) : wealthChange φ R Δ T = 0 ↔ φ = 1 := by
  rw [wealth_effect hR, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hΔ
    · exact (pow_eq_one_iff_of_nonneg hφ0.le hT.ne').1 h.symm
  · intro h; right; rw [h, one_pow]

/-- **Debt-financed tax cuts raise consumption** when `φ < 1`. -/
theorem consumption_rises {β φ R Δ : ℝ} (hR : 0 < R) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hβφ1 : β * φ < 1) (hΔ : 0 < Δ) {T : ℕ} (hT : 0 < T) :
    0 < (1 - β * φ) * wealthChange φ R Δ T := by
  rw [wealth_effect hR]
  have : φ ^ T < 1 := pow_lt_one₀ hφ0.le hφ1 hT.ne'
  apply mul_pos (by linarith) (mul_pos hΔ (by linarith))

/-- **The consumption response** of an agent alive at date 0. -/
theorem consumption_change {β φ R Δ W c0 c0' : ℝ} (hR : 0 < R) {T : ℕ}
    (hc : c0 = (1 - β * φ) * W) (hc' : c0' = (1 - β * φ) * (W + wealthChange φ R Δ T)) :
    c0' - c0 = (1 - β * φ) * Δ * (1 - φ ^ T) := by
  rw [hc, hc', wealth_effect hR]; ring

/-- **Longer delays, larger effects.** -/
theorem wealth_effect_strictMono {φ R Δ : ℝ} (hR : 0 < R) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hΔ : 0 < Δ) : StrictMono (wealthChange φ R Δ) := by
  intro T T' h
  rw [wealth_effect hR, wealth_effect hR]
  have : φ ^ T' < φ ^ T := pow_lt_pow_right_of_lt_one₀ hφ0 hφ1 h
  nlinarith

/-- Aggregate dynamics with cohorts: consumption rule, human wealth
recursion (discounted at `R/φ`), and asset accumulation at `R`. -/
structure AggPath (β R φ : ℝ) where
  A : ℕ → ℝ
  C : ℕ → ℝ
  H : ℕ → ℝ
  Y : ℕ → ℝ
  hC : ∀ t, C t = (1 - β * φ) * (A t + H t)
  hH : ∀ t, H t = Y t + φ / R * H (t + 1)
  hA : ∀ t, A (t + 1) = R * (A t + Y t - C t)

/-- **The aggregate Euler equation with generational turnover.** -/
theorem agg_euler {β R φ : ℝ} (hR : 0 < R) (hφ : 0 < φ) (P : AggPath β R φ) (t : ℕ) :
    P.C (t + 1) = β * R * P.C t - (1 - β * φ) * (1 - φ) / φ * P.A (t + 1) := by
  have hH : P.H (t + 1) = R / φ * (P.H t - P.Y t) := by
    have := P.hH t
    field_simp
    rw [this]; field_simp; ring
  rw [P.hC (t + 1), hH, P.hC t]
  have hA := P.hA t
  rw [P.hC t] at hA
  field_simp
  rw [hA]; ring

/-- With infinite horizons the standard Euler equation obtains. -/
theorem agg_euler_infinite {β R : ℝ} (hR : 0 < R) (P : AggPath β R 1) (t : ℕ) :
    P.C (t + 1) = β * R * P.C t := by
  have := agg_euler hR one_pos P t; simpa using this

/-- **Steady-state assets.** -/
theorem steady_assets {β R φ A C : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hβφ1 : β * φ < 1)
    (h : C = β * R * C - (1 - β * φ) * (1 - φ) / φ * A) :
    A = φ * (β * R - 1) * C / ((1 - β * φ) * (1 - φ)) := by
  have h1 : 1 - β * φ ≠ 0 := by linarith
  have h2 : 1 - φ ≠ 0 := by linarith
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  field_simp at h
  linarith

theorem steady_assets_zero {β R φ A C : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hβφ1 : β * φ < 1)
    (hβR : β * R = 1) (h : C = β * R * C - (1 - β * φ) * (1 - φ) / φ * A) : A = 0 := by
  rw [steady_assets hφ0 hφ1 hβφ1 h, hβR]; simp

/-- **A constant aggregate path** with `βR = 1` and finite horizons has zero
aggregate assets. -/
theorem constant_path_assets {β R φ : ℝ} (hR : 0 < R) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hβφ1 : β * φ < 1) (hβR : β * R = 1) (P : AggPath β R φ)
    (hconstA : ∀ t, P.A t = P.A 0) (hconstC : ∀ t, P.C t = P.C 0) : P.A 0 = 0 := by
  have h := agg_euler hR hφ0 P 0
  rw [hconstC 1, hconstA 1] at h
  exact steady_assets_zero hφ0 hφ1 hβφ1 hβR h

end PerpetualYouth
end Econ

end
