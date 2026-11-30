/-
# Baumol–Tobin: the square-root rule for money demand

Baumol (1952), "The Transactions Demand for Cash: An Inventory Theoretic
Approach", QJE; Tobin (1956), REStat; Romer, *Advanced Macroeconomics*
(5th ed.), §11 problems; Walsh, *Monetary Theory and Policy*, §3.

**Setting.** An agent spends income `Y > 0` evenly over a period and holds
it in an interest-bearing asset paying nominal rate `i > 0`, making `N`
withdrawals of equal size `Y/N`, each costing `b > 0`. Average money
holdings are `Y/(2N)`, so the total cost is `cost N = bN + iY/(2N)`
(continuous `N > 0`).

**Results.**
* `cost_eq`: `cost N = cost N* + b (N − N*)²/N` with
  `N* = √(iY/(2b))`, so `cost_min`, `cost_lt`: `N*` is the unique minimizer
  over `N > 0`; `cost_star`: the minimum cost is `√(2biY)`.
* `money_demand`: optimal average holdings are `M = Y/(2N*) = √(bY/(2i))`,
  the **square-root rule**.
* `income_homogeneity`, `interest_homogeneity`: `M(i, κY) = √κ M(i, Y)` and
  `M(κi, Y) = M(i, Y)/√κ`; `income_elasticity`, `interest_elasticity`
  (derivatives) and `income_elasticity_eq`, `interest_elasticity_eq`: the
  elasticities are exactly `1/2` and `−1/2` (economies of scale in cash
  management).
* `price_homogeneity`: with `b` and `Y` nominal, `M(pb, i, pY) = p M(b, i, Y)`:
  nominal money demand is proportional to the price level, so real balances
  `M/p = √(b_real Y_real/(2i))`.
* `velocity`, `velocity_strictMonoOn`: `Y/M = √(2iY/b)`, strictly
  increasing in the interest rate.

**Deviations.** The number of withdrawals is treated as continuous (the
integer problem is not formalized); no uncertainty (Miller–Orr).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace BaumolTobin

open Real

/-- Primitives: brokerage cost `b`, nominal rate `i`, income `Y`. -/
structure Params where
  b : ℝ
  i : ℝ
  Y : ℝ
  hb : 0 < b
  hi : 0 < i
  hY : 0 < Y

namespace Params

variable (P : Params)

/-- Total cost of `N` withdrawals. -/
def cost (N : ℝ) : ℝ := P.b * N + P.i * P.Y / (2 * N)

/-- The optimal number of withdrawals. -/
def Nstar : ℝ := √(P.i * P.Y / (2 * P.b))

theorem Nstar_pos : 0 < P.Nstar :=
  sqrt_pos.2 (div_pos (mul_pos P.hi P.hY) (mul_pos two_pos P.hb))

theorem Nstar_sq : P.Nstar ^ 2 = P.i * P.Y / (2 * P.b) :=
  sq_sqrt (div_pos (mul_pos P.hi P.hY) (mul_pos two_pos P.hb)).le

theorem cost_eq {N : ℝ} (hN : 0 < N) :
    P.cost N = P.cost P.Nstar + P.b * (N - P.Nstar) ^ 2 / N := by
  have h1 := P.Nstar_pos.ne'
  have hb := P.hb.ne'
  have e : P.i * P.Y = 2 * P.b * P.Nstar ^ 2 := by rw [P.Nstar_sq]; field_simp
  unfold cost
  rw [e]
  field_simp
  ring

/-- **`N*` minimizes the cost.** -/
theorem cost_min {N : ℝ} (hN : 0 < N) : P.cost P.Nstar ≤ P.cost N := by
  rw [P.cost_eq hN]
  have : 0 ≤ P.b * (N - P.Nstar) ^ 2 / N := by have := P.hb; positivity
  linarith

/-- **Uniqueness.** -/
theorem cost_lt {N : ℝ} (hN : 0 < N) (hne : N ≠ P.Nstar) : P.cost P.Nstar < P.cost N := by
  rw [P.cost_eq hN]
  have : 0 < P.b * (N - P.Nstar) ^ 2 / N :=
    div_pos (mul_pos P.hb (pow_pos_of_ne_zero (sub_ne_zero.2 hne))) hN
  linarith
where
  pow_pos_of_ne_zero {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- The minimum cost `√(2biY)`. -/
theorem cost_star : P.cost P.Nstar = √(2 * P.b * P.i * P.Y) := by
  have h1 := P.Nstar_pos
  have hb := P.hb
  have e : √(2 * P.b * P.i * P.Y) = 2 * P.b * P.Nstar := by
    rw [show 2 * P.b * P.i * P.Y = (2 * P.b * P.Nstar) ^ 2 by
      rw [mul_pow, P.Nstar_sq]; field_simp]
    exact sqrt_sq (by positivity)
  rw [e, cost]
  have e2 : P.i * P.Y = 2 * P.b * P.Nstar ^ 2 := by rw [P.Nstar_sq]; field_simp
  rw [e2]; field_simp; ring

/-- Optimal average money holdings. -/
def M (b i Y : ℝ) : ℝ := √(b * Y / (2 * i))

/-- **The square-root rule.** -/
theorem money_demand : P.Y / (2 * P.Nstar) = M P.b P.i P.Y := by
  have h1 := P.Nstar_pos
  rw [M, eq_comm, sqrt_eq_iff_mul_self_eq_of_pos (div_pos P.hY (by linarith))]
  have hb := P.hb.ne'; have hi := P.hi.ne'; have hY := P.hY.ne'
  rw [div_mul_div_comm, show 2 * P.Nstar * (2 * P.Nstar) = 4 * P.Nstar ^ 2 by ring, P.Nstar_sq]
  field_simp
  ring

/-- **Income homogeneity of degree 1/2.** -/
theorem income_homogeneity (b i Y : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) : M b i (κ * Y) = √κ * M b i Y := by
  rw [M, M, ← sqrt_mul hκ]; ring_nf

/-- **Interest homogeneity of degree −1/2.** -/
theorem interest_homogeneity (b i Y : ℝ) {κ : ℝ} (hκ : 0 < κ) : M b (κ * i) Y = M b i Y / √κ := by
  rw [M, M, ← sqrt_div' _ hκ.le]
  congr 1
  field_simp

theorem M_sq : M P.b P.i P.Y ^ 2 = P.b * P.Y / (2 * P.i) := by
  have := P.hb; have := P.hi; have := P.hY
  exact sq_sqrt (by positivity)

theorem M_pos : 0 < M P.b P.i P.Y := by
  have := P.hb; have := P.hi; have := P.hY
  exact sqrt_pos.2 (by positivity)

/-- **Income elasticity `1/2`**: `dM/dY = M/(2Y)`. -/
theorem income_elasticity : HasDerivAt (fun Y => M P.b P.i Y) (M P.b P.i P.Y / (2 * P.Y)) P.Y := by
  have hpos : 0 < P.b * P.Y / (2 * P.i) := by have := P.hb; have := P.hi; have := P.hY; positivity
  have h := (HasDerivAt.const_mul P.b (hasDerivAt_id P.Y) |>.div_const (2 * P.i)).sqrt hpos.ne'
  refine h.congr_deriv ?_
  have hS := P.M_pos
  have hS2 := P.M_sq
  have hY := P.hY.ne'; have hi := P.hi.ne'
  simp only [id, mul_one]
  change P.b / (2 * P.i) / (2 * M P.b P.i P.Y) = M P.b P.i P.Y / (2 * P.Y)
  symm
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  have h2 : M P.b P.i P.Y ^ 2 * (2 * P.i) = P.b * P.Y := by rw [hS2]; field_simp
  linear_combination h2

/-- **Interest elasticity `−1/2`**: `dM/di = −M/(2i)`. -/
theorem interest_elasticity :
    HasDerivAt (fun i => M P.b i P.Y) (-(M P.b P.i P.Y / (2 * P.i))) P.i := by
  have hpos : 0 < P.b * P.Y / (2 * P.i) := by have := P.hb; have := P.hi; have := P.hY; positivity
  have hd : HasDerivAt (fun i => P.b * P.Y / (2 * i)) (P.b * P.Y / 2 * (-(P.i ^ 2)⁻¹)) P.i := by
    have := (hasDerivAt_inv P.hi.ne').const_mul (P.b * P.Y / 2)
    convert this using 1
    funext i; field_simp
  have h := hd.sqrt hpos.ne'
  refine h.congr_deriv ?_
  have hS := P.M_pos
  have hS2 := P.M_sq
  have hi := P.hi.ne'
  change P.b * P.Y / 2 * (-(P.i ^ 2)⁻¹) / (2 * M P.b P.i P.Y) = -(M P.b P.i P.Y / (2 * P.i))
  symm
  field_simp
  have h2 : M P.b P.i P.Y ^ 2 * (2 * P.i) = P.b * P.Y := by rw [hS2]; field_simp
  linear_combination -h2

/-- **Velocity** `Y/M = √(2iY/b)`. -/
theorem velocity : P.Y / M P.b P.i P.Y = √(2 * P.i * P.Y / P.b) := by
  have hS := P.M_pos
  have hS2 := P.M_sq
  rw [eq_comm, sqrt_eq_iff_mul_self_eq_of_pos (div_pos P.hY hS)]
  have := P.hb.ne'; have := P.hi.ne'; have := P.hY.ne'
  rw [div_mul_div_comm, ← sq, ← sq, hS2]
  field_simp

/-- **Income elasticity is exactly `1/2`.** -/
theorem income_elasticity_eq :
    deriv (fun Y => M P.b P.i Y) P.Y * P.Y / M P.b P.i P.Y = 1 / 2 := by
  rw [P.income_elasticity.deriv]
  have := P.M_pos.ne'; have := P.hY.ne'
  field_simp

/-- **Interest elasticity is exactly `−1/2`.** -/
theorem interest_elasticity_eq :
    deriv (fun i => M P.b i P.Y) P.i * P.i / M P.b P.i P.Y = -1 / 2 := by
  rw [P.interest_elasticity.deriv]
  have := P.M_pos.ne'; have := P.hi.ne'
  field_simp

/-- **Price homogeneity**: nominal money demand is proportional to `p`. -/
theorem price_homogeneity {p : ℝ} (hp : 0 ≤ p) : M (p * P.b) P.i (p * P.Y) = p * M P.b P.i P.Y := by
  rw [M, M, show p * P.b * (p * P.Y) / (2 * P.i) = p ^ 2 * (P.b * P.Y / (2 * P.i)) by ring,
    sqrt_mul (sq_nonneg p), sqrt_sq hp]

/-- **Velocity rises with the interest rate.** -/
theorem velocity_strictMonoOn : StrictMonoOn (fun i => P.Y / M P.b i P.Y) (Set.Ioi 0) := by
  intro i hi j hj hij
  have e : ∀ k : ℝ, 0 < k → P.Y / M P.b k P.Y = √(2 * k * P.Y / P.b) := fun k hk =>
    velocity ⟨P.b, k, P.Y, P.hb, hk, P.hY⟩
  simp only
  rw [e i hi, e j hj]
  apply sqrt_lt_sqrt (by have := P.hb; have := P.hY; have : (0:ℝ) < i := hi; positivity)
  have := P.hb; have := P.hY
  exact div_lt_div_of_pos_right (by nlinarith) P.hb

end Params
end BaumolTobin
end Econ

end
