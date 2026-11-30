/-
# Competitive equilibrium in the Brock–Mirman economy: both welfare theorems

Prescott–Mehra (1980); Stokey–Lucas–Prescott §2.2 and ch. 15–16;
Ljungqvist–Sargent ch. 12 (sequential and recursive competitive equilibrium);
Acemoglu, *Introduction to Modern Economic Growth*, §8.6.

**The economy.** A representative household owns the capital stock and one
unit of labour, supplied inelastically. Each period it rents capital to firms
at the rental rate `r_t` and works for the wage `w_t`; capital depreciates
fully, so its budget is `c_t + a_{t+1} = r_t a_t + w_t`, with `a_{t+1} ≥ 0`
(no borrowing). It maximizes `Σ β^t log c_t` (`HHOptimal`, with the same
partial-sum optimality criterion as `IsOptimalPlan`). A competitive firm
rents capital `K` and labour `L` and produces `K^α L^{1-α}`
(`IsFirmOptimal`: it maximizes profit at given prices). A **competitive
equilibrium** (`IsCE`) is a capital path `k` and price paths `r, w` such that
the household's optimal plan is `k` (capital market clears), the firm's
optimal choice is `(k_t, 1)` (labour market clears), and so (Walras) the
goods market clears: `r_t k_t + w_t = k_t^α`, i.e. `c_t + k_{t+1} = k_t^α`
(`goods_clearing`).

**Results.**
* `isFirmOptimal_iff`: the firm's choice `(k, 1)` is optimal iff prices are
  the marginal products `r = α k^{α-1}`, `w = (1-α) k^α` (profit is then zero).
* `planner_isCE` (**second welfare theorem**): the planner's plan
  `k_{t+1} = αβ k_t^α` of `BrockMirman`, with marginal-product prices, is a
  competitive equilibrium. The household's optimality is proved from its own
  Euler equation and transversality condition at the given prices.
* `isCE_optimal` (**first welfare theorem**): in every competitive
  equilibrium the capital path is optimal for the planner, and its utility is
  the planner's value `V(k₀)`. Concavity of the technology makes every
  planner-feasible plan affordable for the household at equilibrium prices,
  with at least as much consumption.
* `optimal_plan_unique`: the planner's optimal plan is unique (strict
  concavity of `log` and of `k^α`).
* `isCE_iff` (**equivalence**): `(k, r, w)` is a competitive equilibrium iff
  `k` is the planner's plan and prices are the marginal products. So the
  competitive equilibrium exists, is unique, and coincides with the planner's
  solution.

**Scope.** Log utility, Cobb–Douglas technology, full depreciation, one
representative household (the decentralization of `BrockMirman`). The
equilibrium is sequential (prices are sequences); the recursive formulation
(prices as functions of aggregate capital, a law of motion `K' = H(K)`) is
not formalized, but at the equilibrium it is `H(K) = αβ K^α`,
`r(K) = α K^{α-1}`, `w(K) = (1-α) K^α`. The household may not borrow
(`a_{t+1} ≥ 0`); at the equilibrium it holds positive capital, so the
constraint is slack along the equilibrium path. Whether a looser borrowing
limit (e.g. the natural one) would change the equilibrium is not formalized.
-/
module

public import EconLean.Macro.DP.BrockMirman
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Econ

namespace CompetitiveGrowth

open Real Filter Topology Set Finset

/-! ### Firms -/

/-- Cobb–Douglas output `K^α L^{1-α}`. -/
noncomputable def output (α K L : ℝ) : ℝ := K ^ α * L ^ (1 - α)

/-- The firm's choice `(k, 1)` (capital `k`, the unit of labour) **maximizes
profit** at rental rate `r` and wage `w`, over all `K, L ≥ 0`. -/
def IsFirmOptimal (α r w k : ℝ) : Prop :=
  ∀ K L : ℝ, 0 ≤ K → 0 ≤ L → output α K L - r * K - w * L ≤ output α k 1 - r * k - w * 1

/-- The marginal product of capital, `α k^{α-1}`. -/
noncomputable def rental (α k : ℝ) : ℝ := α * k ^ (α - 1)

/-- The marginal product of labour at `L = 1`, `(1-α) k^α`. -/
noncomputable def wage (α k : ℝ) : ℝ := (1 - α) * k ^ α

/-! ### The household -/

/-- A **feasible plan** for the household from assets `a₀` at prices `r, w`:
positive consumption `c_t = r_t a_t + w_t - a_{t+1} > 0` and no borrowing,
`a_{t+1} ≥ 0`. -/
def HHFeasible (r w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = a₀ ∧ ∀ t, 0 ≤ a (t + 1) ∧ a (t + 1) < r t * a t + w t

/-- The household's partial utility `Σ_{t<n} β^t log c_t`. -/
noncomputable def hhPayoff (β : ℝ) (r w : ℕ → ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, β ^ t * log (r t * a t + w t - a (t + 1))

/-- The household's plan `a` is **optimal** at prices `r, w`: it is feasible
and no feasible plan does better in the limit (as in `IsOptimalPlan`). -/
def HHOptimal (β : ℝ) (r w : ℕ → ℝ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  HHFeasible r w a₀ a ∧ ∀ a', HHFeasible r w a₀ a' → ∀ ε > 0,
    ∀ᶠ n in atTop, hhPayoff β r w a' n ≤ hhPayoff β r w a n + ε

/-- A **competitive equilibrium** from capital `k₀`: capital path `k`, rental
rates `r` and wages `w` such that the firm's choice `(k_t, 1)` is
profit-maximizing every period and `k` is the household's optimal plan (so
the capital and labour markets clear). -/
structure IsCE (α β k₀ : ℝ) (k r w : ℕ → ℝ) : Prop where
  pos : ∀ t, 0 < k t
  firm : ∀ t, IsFirmOptimal α (r t) (w t) (k t)
  household : HHOptimal β r w k₀ k

variable {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)

include hα0 hα1

omit hα0 hα1 in
/-- Factor payments exhaust output: `r k + w = k^α`. -/
theorem rental_mul_add_wage {k : ℝ} (hk : 0 < k) : rental α k * k + wage α k = k ^ α := by
  simp only [rental, wage]
  rw [rpow_sub_one hk.ne']
  field_simp
  ring

/-- **Concavity of the technology**: `K^α L^{1-α} ≤ r K + w L` at the
marginal-product prices of `(k, 1)` (the tangent plane). -/
theorem output_le {k : ℝ} (hk : 0 < k) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    output α K L ≤ rental α k * K + wage α k * L := by
  have h := geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
    (div_nonneg hK hk.le) hL (by ring)
  have hka : 0 < k ^ α := rpow_pos_of_pos hk α
  have e1 : output α K L = k ^ α * ((K / k) ^ α * L ^ (1 - α)) := by
    rw [div_rpow hK hk.le, output]
    field_simp
  rw [e1, rental, wage, rpow_sub_one hk.ne']
  calc k ^ α * ((K / k) ^ α * L ^ (1 - α)) ≤ k ^ α * (α * (K / k) + (1 - α) * L) :=
        mul_le_mul_of_nonneg_left h hka.le
    _ = α * (k ^ α / k) * K + (1 - α) * k ^ α * L := by field_simp

/-- **Firm optimality ⇔ marginal-product pricing**: the firm's choice
`(k, 1)`, `k > 0`, maximizes profit at `(r, w)` iff `r = α k^{α-1}` and
`w = (1-α) k^α`. -/
theorem isFirmOptimal_iff {k r w : ℝ} (hk : 0 < k) :
    IsFirmOptimal α r w k ↔ r = rental α k ∧ w = wage α k := by
  have h1 : ∀ K, 0 < K → output α K 1 = K ^ α := fun K _ => by simp [output]
  constructor
  · intro h
    -- the first-order condition in `K`, at `L = 1`
    have hmax : IsLocalMax (fun K => K ^ α - r * K) k := by
      filter_upwards [Ioi_mem_nhds hk] with K hK
      have := h K 1 (le_of_lt hK) zero_le_one
      rw [h1 K hK, h1 k hk] at this
      linarith
    have hd : HasDerivAt (fun K => K ^ α - r * K) (α * k ^ (α - 1) - r) k := by
      simpa using (hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).fun_sub
        ((hasDerivAt_id k).const_mul r)
    have hr : r = rental α k := by
      have := hmax.hasDerivAt_eq_zero hd
      simp only [rental]; linarith
    -- zero profit, from scaling `(t k, t)` with `t = 0` and `t = 2`
    have h0 := h 0 0 le_rfl le_rfl
    have h2 := h (2 * k) 2 (by linarith) zero_le_two
    have e0 : output α 0 0 = 0 := by simp [output, zero_rpow hα0.ne']
    have e2 : output α (2 * k) 2 = 2 * k ^ α := by
      rw [output, mul_rpow zero_le_two hk.le, mul_comm (2 ^ α) (k ^ α), mul_assoc,
        ← rpow_add zero_lt_two, add_sub_cancel, rpow_one]
      ring
    rw [e0, h1 k hk] at h0
    rw [e2, h1 k hk] at h2
    refine ⟨hr, ?_⟩
    have hw : w = k ^ α - r * k := by linarith
    rw [hw, hr, ← rental_mul_add_wage hk]
    ring
  · rintro ⟨rfl, rfl⟩ K L hK hL
    have := output_le hα0 hα1 hk hK hL
    rw [h1 k hk, ← rental_mul_add_wage hk]
    linarith

/-- **Goods-market clearing (Walras)**: in a competitive equilibrium factor
payments exhaust output, `r_t k_t + w_t = k_t^α`; so household consumption
`c_t = r_t k_t + w_t - k_{t+1}` satisfies `c_t + k_{t+1} = k_t^α`. -/
theorem goods_clearing {k₀ : ℝ} {k r w : ℕ → ℝ} (h : IsCE α β k₀ k r w) (t : ℕ) :
    r t * k t + w t = k t ^ α := by
  obtain ⟨hr, hw⟩ := (isFirmOptimal_iff hα0 hα1 (h.pos t)).1 (h.firm t)
  rw [hr, hw]
  exact rental_mul_add_wage (h.pos t)

/-! ### The second welfare theorem -/

variable (hβ0 : 0 < β) (hβ1 : β < 1)

include hβ0 hβ1

/-- **Second welfare theorem**: the planner's plan `k_{t+1} = αβ k_t^α`
(`BrockMirman.brockMirman_value`) with marginal-product prices
`r_t = α k_t^{α-1}`, `w_t = (1-α) k_t^α` is a competitive equilibrium. -/
theorem planner_isCE {k₀ : ℝ} (hk₀ : 0 < k₀) :
    IsCE α β k₀ (planOf (fun k => α * β * k ^ α) k₀)
      (fun t => rental α (planOf (fun k => α * β * k ^ α) k₀ t))
      (fun t => wage α (planOf (fun k => α * β * k ^ α) k₀ t)) := by
  set ks := planOf (fun k => α * β * k ^ α) k₀ with hks
  have hab := mul_pos hα0 hβ0
  have hab1 : α * β < 1 := by nlinarith
  have h1ab : (0 : ℝ) < 1 - α * β := by linarith
  have hpos : ∀ t, 0 < ks t := fun t => (BrockMirman.policy_plan_bounds hα0 hα1 hβ0 hk₀ t).1
  have hsucc : ∀ t, ks (t + 1) = α * β * ks t ^ α := fun t => planOf_succ _ _ t
  set r : ℕ → ℝ := fun t => rental α (ks t)
  set w : ℕ → ℝ := fun t => wage α (ks t)
  have hrw : ∀ t, r t * ks t + w t = ks t ^ α := fun t => rental_mul_add_wage (hpos t)
  -- consumption along the plan: `c_t = (1 - αβ) k_t^α`
  have hc : ∀ t, r t * ks t + w t - ks (t + 1) = (1 - α * β) * ks t ^ α := fun t => by
    rw [hrw, hsucc]; ring
  have hcpos : ∀ t, 0 < (1 - α * β) * ks t ^ α := fun t =>
    mul_pos h1ab (rpow_pos_of_pos (hpos t) α)
  -- `r_t / c_t = α / ((1 - αβ) k_t)` and the Euler equation `β r_{t+1} / c_{t+1} = 1 / c_t`
  have hrc : ∀ t, r t / ((1 - α * β) * ks t ^ α) = α / ((1 - α * β) * ks t) := fun t => by
    have := hpos t
    have := rpow_pos_of_pos (hpos t) α
    simp only [r, rental]
    rw [rpow_sub_one (hpos t).ne']
    field_simp
  have heuler : ∀ t, β * (r (t + 1) / ((1 - α * β) * ks (t + 1) ^ α)) =
      1 / ((1 - α * β) * ks t ^ α) := fun t => by
    rw [hrc, hsucc]
    have := rpow_pos_of_pos (hpos t) α
    field_simp
  have hfeas : HHFeasible r w k₀ ks := ⟨rfl, fun t => by
    refine ⟨(hpos (t + 1)).le, ?_⟩
    have := hc t; have := hcpos t; linarith⟩
  refine ⟨hpos, fun t => (isFirmOptimal_iff hα0 hα1 (hpos t)).2 ⟨rfl, rfl⟩, hfeas, ?_⟩
  intro a ha ε hε
  -- `D_t = β^t r_t / c_t`; concavity of `log` and the Euler equation telescope
  set D : ℕ → ℝ := fun t => β ^ t * (r t / ((1 - α * β) * ks t ^ α))
  have hD : ∀ t, β ^ t / ((1 - α * β) * ks t ^ α) = D (t + 1) := fun t => by
    simp only [D]
    rw [pow_succ, mul_assoc, heuler t, mul_one_div]
  have hapos : ∀ t, 0 < r t * a t + w t - a (t + 1) := fun t => by linarith [(ha.2 t).2]
  have hstep : ∀ t, β ^ t * log (r t * a t + w t - a (t + 1)) ≤
      β ^ t * log (r t * ks t + w t - ks (t + 1)) +
        (D t * (a t - ks t) - D (t + 1) * (a (t + 1) - ks (t + 1))) := by
    intro t
    set c := r t * ks t + w t - ks (t + 1)
    set c' := r t * a t + w t - a (t + 1)
    have hcC : c = (1 - α * β) * ks t ^ α := hc t
    have hcp : 0 < c := by rw [hcC]; exact hcpos t
    have hlog : log c' ≤ log c + (c' - c) / c := by
      have := log_le_sub_one_of_pos (div_pos (hapos t) hcp)
      rw [log_div (hapos t).ne' hcp.ne'] at this
      have e : c' / c - 1 = (c' - c) / c := by field_simp
      linarith
    have hlin : β ^ t * ((c' - c) / c) =
        D t * (a t - ks t) - D (t + 1) * (a (t + 1) - ks (t + 1)) := by
      have hnum : c' - c = r t * (a t - ks t) - (a (t + 1) - ks (t + 1)) := by
        simp only [c, c']; ring
      rw [hnum, ← hD t, hcC]
      simp only [D]
      have := hcpos t
      field_simp
    have := mul_le_mul_of_nonneg_left hlog (pow_nonneg hβ0.le t)
    rw [mul_add, hlin] at this
    exact this
  have hsum : ∀ n, hhPayoff β r w a n ≤ hhPayoff β r w ks n + D n * ks n := by
    intro n
    have h := sum_le_sum fun t (_ : t ∈ range n) => hstep t
    rw [sum_add_distrib, sum_range_sub' (fun t => D t * (a t - ks t))] at h
    have ha0 : a 0 - ks 0 = 0 := by rw [ha.1]; simp [hks, planOf]
    have hDn : 0 ≤ D n := by
      simp only [D]
      exact mul_nonneg (pow_nonneg hβ0.le n)
        (div_nonneg (mul_nonneg hα0.le (rpow_pos_of_pos (hpos n) _).le) (hcpos n).le)
    have han : 0 ≤ a n := by
      cases n with
      | zero => rw [ha.1]; exact hk₀.le
      | succ n => exact (ha.2 n).1
    simp only [hhPayoff]
    rw [ha0, mul_zero, zero_sub] at h
    nlinarith
  -- `D_n k_n = β^n α / (1 - αβ) → 0`
  have hDk : ∀ n, D n * ks n = β ^ n * (α / (1 - α * β)) := fun n => by
    simp only [D]
    rw [hrc]
    have := hpos n
    field_simp
  have hlim : Tendsto (fun n : ℕ => β ^ n * (α / (1 - α * β))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (α / (1 - α * β))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  have := hsum n
  rw [hDk] at this
  linarith

/-! ### The first welfare theorem -/

/-- **First welfare theorem**: in every competitive equilibrium the capital
path is optimal for the planner of `BrockMirman` (`max Σ β^t log(k_t^α -
k_{t+1})`), and its utility converges to the planner's value
`V(k₀) = A + (α/(1-αβ)) log k₀`. -/
theorem isCE_optimal {k₀ : ℝ} (hk₀ : 0 < k₀) {k r w : ℕ → ℝ} (h : IsCE α β k₀ k r w) :
    IsOptimalPlan (BrockMirman.Γ α) (BrockMirman.F α) β k₀ k ∧
      Tendsto (partialPayoff (BrockMirman.F α) β k) atTop
        (𝓝 ((log (1 - α * β) + (α * β / (1 - α * β)) * log (α * β)) / (1 - β) +
          α / (1 - α * β) * log k₀)) := by
  have hcl := goods_clearing hα0 hα1 h
  have hprices : ∀ t, r t = rental α (k t) ∧ w t = wage α (k t) := fun t =>
    (isFirmOptimal_iff hα0 hα1 (h.pos t)).1 (h.firm t)
  -- the household's utility of a plan equals the planner's utility along `k`
  have hpay : ∀ n, hhPayoff β r w k n = partialPayoff (BrockMirman.F α) β k n := fun n => by
    simp only [hhPayoff, partialPayoff, BrockMirman.F, hcl]
  have hfeas : IsFeasiblePlan (BrockMirman.Γ α) k₀ k := ⟨h.household.1.1, fun t => by
    have := (h.household.1.2 t).2
    rw [hcl] at this
    exact ⟨h.pos t, h.pos (t + 1), this⟩⟩
  have hopt : IsOptimalPlan (BrockMirman.Γ α) (BrockMirman.F α) β k₀ k := by
    refine ⟨hfeas, fun x hx ε hε => ?_⟩
    -- every planner-feasible plan is affordable for the household, with more consumption
    have hxpos : ∀ t, 0 < x t := fun t => by
      cases t with
      | zero => rw [hx.1]; exact hk₀
      | succ t => exact (hx.2 t).2.1
    have hle : ∀ t, x t ^ α ≤ r t * x t + w t := fun t => by
      have := output_le hα0 hα1 (h.pos t) (hxpos t).le zero_le_one
      rw [(hprices t).1, (hprices t).2]
      simpa [output] using this
    have hxa : HHFeasible r w k₀ x := ⟨hx.1, fun t => ⟨(hxpos (t + 1)).le, by
      have := (hx.2 t).2.2; linarith [hle t]⟩⟩
    have hmono : ∀ n, partialPayoff (BrockMirman.F α) β x n ≤ hhPayoff β r w x n := fun n =>
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (log_le_log (by linarith [(hx.2 t).2.2]) (by linarith [hle t]))
        (pow_nonneg hβ0.le t)
    filter_upwards [h.household.2 x hxa ε hε] with n hn
    rw [hpay] at hn
    exact (hmono n).trans hn
  exact ⟨hopt, (BrockMirman.brockMirman_value hα0 hα1 hβ0 hβ1 hk₀).1.tendsto_of_isOptimalPlan hopt⟩

/-! ### Uniqueness -/

/-- **The planner's optimal plan is unique**: every optimal plan of the
Brock–Mirman problem from `k₀ > 0` is the plan `k_{t+1} = αβ k_t^α`. -/
theorem optimal_plan_unique {k₀ : ℝ} (hk₀ : 0 < k₀) {x : ℕ → ℝ}
    (hx : IsOptimalPlan (BrockMirman.Γ α) (BrockMirman.F α) β k₀ x) :
    x = planOf (fun k => α * β * k ^ α) k₀ := by
  obtain ⟨hV, hopt, hlim⟩ := BrockMirman.brockMirman_value hα0 hα1 hβ0 hβ1 hk₀
  set ks := planOf (fun k => α * β * k ^ α) k₀
  set V := (log (1 - α * β) + (α * β / (1 - α * β)) * log (α * β)) / (1 - β) +
    α / (1 - α * β) * log k₀
  have hxlim := hV.tendsto_of_isOptimalPlan hx
  by_contra hne
  have hex : ∃ t, x t ≠ ks t := by
    by_contra h'
    exact hne (funext fun t => not_not.1 fun h'' => h' ⟨t, h''⟩)
  -- the first date at which the plans differ is `T + 1`
  classical
  set T' := Nat.find hex
  have hT' : x T' ≠ ks T' := Nat.find_spec hex
  have hbefore : ∀ t < T', x t = ks t := fun t ht => not_not.1 (Nat.find_min hex ht)
  obtain ⟨T, hT⟩ : ∃ T, T' = T + 1 := by
    refine ⟨T' - 1, ?_⟩
    rcases Nat.eq_zero_or_pos T' with h0 | h0
    · exfalso; apply hT'; rw [h0]; exact hx.1.1.trans hopt.1.1.symm
    · omega
  have hxT : x T = ks T := hbefore T (by omega)
  rw [hT] at hT'
  -- the midpoint plan
  set m : ℕ → ℝ := fun t => (x t + ks t) / 2
  have hfeas_ks := hopt.1
  have hxpos : ∀ t, 0 < x t := fun t => (hx.1.2 t).1
  have hkspos : ∀ t, 0 < ks t := fun t => (hfeas_ks.2 t).1
  have hconc : ∀ t, (x t ^ α + ks t ^ α) / 2 ≤ m t ^ α := fun t => by
    have := (Real.strictConcaveOn_rpow hα0 hα1).concaveOn.2 (mem_Ici.2 (hxpos t).le)
      (mem_Ici.2 (hkspos t).le) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    simp only [m]
    convert this using 2 <;> ring
  have hmfeas : IsFeasiblePlan (BrockMirman.Γ α) k₀ m := by
    refine ⟨by simp only [m, hx.1.1, hfeas_ks.1]; ring, fun t => ?_⟩
    have h1 := hx.1.2 t
    have h2 := hfeas_ks.2 t
    refine ⟨by simp only [m]; linarith [h1.1, h2.1], by simp only [m]; linarith [h1.2.1, h2.2.1],
      ?_⟩
    have := hconc t
    simp only [m] at this ⊢
    linarith [h1.2.2, h2.2.2]
  -- consumption
  set c : ℕ → ℝ := fun t => x t ^ α - x (t + 1)
  set c' : ℕ → ℝ := fun t => ks t ^ α - ks (t + 1)
  have hc : ∀ t, 0 < c t := fun t => by have := (hx.1.2 t).2.2; simp only [c]; linarith
  have hc' : ∀ t, 0 < c' t := fun t => by have := (hfeas_ks.2 t).2.2; simp only [c']; linarith
  have hterm : ∀ t, (log (c t) + log (c' t)) / 2 ≤ log (m t ^ α - m (t + 1)) := fun t => by
    have hmid : (c t + c' t) / 2 ≤ m t ^ α - m (t + 1) := by
      have := hconc t; simp only [c, c', m] at this ⊢; linarith
    have hl := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 (hc t)) (mem_Ioi.2 (hc' t))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hl
    have hp : 0 < (c t + c' t) / 2 := by linarith [hc t, hc' t]
    calc (log (c t) + log (c' t)) / 2 = 1 / 2 * log (c t) + 1 / 2 * log (c' t) := by ring
      _ ≤ log (1 / 2 * c t + 1 / 2 * c' t) := hl
      _ = log ((c t + c' t) / 2) := by ring_nf
      _ ≤ log (m t ^ α - m (t + 1)) := log_le_log hp hmid
  -- strict gain at date `T`
  have hcT : c T ≠ c' T := by
    simp only [c, c', hxT]
    intro h'; exact hT' (by linarith)
  have hstrict : (log (c T) + log (c' T)) / 2 < log ((c T + c' T) / 2) := by
    have hl := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (hc T)) (mem_Ioi.2 (hc' T)) hcT
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hl
    calc (log (c T) + log (c' T)) / 2 = 1 / 2 * log (c T) + 1 / 2 * log (c' T) := by ring
      _ < log (1 / 2 * c T + 1 / 2 * c' T) := hl
      _ = log ((c T + c' T) / 2) := by ring_nf
  have hmT : m T ^ α - m (T + 1) = (c T + c' T) / 2 := by
    simp only [m, c, c', hxT]; ring_nf
  set δ := β ^ T * (log ((c T + c' T) / 2) - (log (c T) + log (c' T)) / 2)
  have hδ : 0 < δ := mul_pos (pow_pos hβ0 T) (by linarith)
  have hgain : ∀ n, T < n → (partialPayoff (BrockMirman.F α) β x n +
      partialPayoff (BrockMirman.F α) β ks n) / 2 + δ ≤
      partialPayoff (BrockMirman.F α) β m n := by
    intro n hn
    set g : ℕ → ℝ := fun t => β ^ t * (log (m t ^ α - m (t + 1)) -
      (log (c t) + log (c' t)) / 2)
    have hg : ∀ t, 0 ≤ g t := fun t =>
      mul_nonneg (pow_nonneg hβ0.le t) (by linarith [hterm t])
    have hgT : g T = δ := by simp only [g, δ, hmT]
    have hsingle := single_le_sum (fun t _ => hg t) (mem_range.2 hn)
    rw [hgT] at hsingle
    have e : partialPayoff (BrockMirman.F α) β m n - (partialPayoff (BrockMirman.F α) β x n +
        partialPayoff (BrockMirman.F α) β ks n) / 2 = ∑ t ∈ range n, g t := by
      simp only [partialPayoff, BrockMirman.F, g, c, c', mul_sub, sum_sub_distrib, mul_div_assoc',
        mul_add]
      rw [← sum_add_distrib, sum_div]
    linarith
  -- contradiction with the optimal value
  have havg : Tendsto (fun n => (partialPayoff (BrockMirman.F α) β x n +
      partialPayoff (BrockMirman.F α) β ks n) / 2) atTop (𝓝 V) := by
    have := (hxlim.add hlim).div_const 2
    simpa [add_halves] using this
  have h1 := hV.2 m hmfeas (δ / 2) (by positivity)
  have h2 := havg.eventually (lt_mem_nhds (by linarith : V - δ / 4 < V))
  obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and (eventually_gt_atTop T))).exists
  linarith [hgain n hn3]

/-- **Competitive equilibrium ⇔ planner's solution**: `(k, r, w)` is a
competitive equilibrium from `k₀ > 0` iff `k` is the planner's plan
`k_{t+1} = αβ k_t^α` and prices are the marginal products
`r_t = α k_t^{α-1}`, `w_t = (1-α) k_t^α`. In particular the competitive
equilibrium exists and is unique. -/
theorem isCE_iff {k₀ : ℝ} (hk₀ : 0 < k₀) (k r w : ℕ → ℝ) :
    IsCE α β k₀ k r w ↔ k = planOf (fun k => α * β * k ^ α) k₀ ∧
      r = (fun t => rental α (k t)) ∧ w = (fun t => wage α (k t)) := by
  constructor
  · intro h
    refine ⟨optimal_plan_unique hα0 hα1 hβ0 hβ1 hk₀ (isCE_optimal hα0 hα1 hβ0 hβ1 hk₀ h).1,
      funext fun t => ((isFirmOptimal_iff hα0 hα1 (h.pos t)).1 (h.firm t)).1,
      funext fun t => ((isFirmOptimal_iff hα0 hα1 (h.pos t)).1 (h.firm t)).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact planner_isCE hα0 hα1 hβ0 hβ1 hk₀

end CompetitiveGrowth

end Econ
