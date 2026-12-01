/-
# Werning's as-if result in the zero-liquidity limit

Werning, "Incomplete Markets and Aggregate Demand", NBER WP 21448 (2015), §3;
Krusell–Mori–Smith, "Asset Prices in a Huggett Economy", JET (2011);
Ravn–Sterk (2017) and Acharya–Dogra (2020) for cyclical risk.

**The economy.** Aggregate income follows a finite Markov chain: in aggregate
state `g` it is `Y(g) > 0`, with transitions `P g g'`. A household's income is
a share `s(e) > 0` of aggregate income, where the idiosyncratic state `e`
moves with probabilities `T g g' e e'` that may depend on the aggregate
transition (cyclical risk). Utility is CRRA, `u'(c) = c^{-σ}`, `σ > 0`.

**Zero liquidity.** Bonds are in zero net supply and households cannot borrow,
so in equilibrium nobody trades and `c = Y(g) s(e)`. A household's valuation of
a one-period bond is `v(g, e) = β E[u'(c') | g, e] / u'(c)`. Any price at
which nobody wants to save supports autarky; the standard selection
(Krusell–Mori–Smith, the limit of vanishing borrowing limits) makes the
household valuing bonds most indifferent (`IsZLPrice`), so
`q(g) = max_e v(g, e)` (`isZLPrice_iff`) and the gross interest rate is
`1/q(g)`.

**Results.**
* `v_eq`: `v(g, e) = β Σ_{g'} P g g' (Y(g')/Y(g))^{-σ} κ(g, g', e)`, where
  `κ(g, g', e) = Σ_{e'} T g g' e e' (s(e')/s(e))^{-σ}` is the idiosyncratic
  marginal-utility factor.
* `as_if` (**Werning's as-if result**): if the idiosyncratic factor does not
  depend on the aggregate transition (acyclical risk, e.g. `T` independent of
  `g, g'`: `as_if_of_acyclical`), then
  `q(g) = β̂ Σ_{g'} P g g' (Y(g')/Y(g))^{-σ}`, the representative-agent Euler
  equation for bonds with a modified discount factor `β̂ = β max_e κ(e)`:
  the interest rate responds to expected aggregate income growth exactly as
  in the representative-agent model (an Euler-equation equivalence; this
  endowment economy has no separate aggregate-demand block).
* `betaHat_ge`: `β̂ ≥ β`; incomplete markets lower interest rates (more
  "patience"), with strict inequality (`betaHat_gt`) when the richest
  household can fall.
* `more_risk_ge`: if idiosyncratic risk is at least its benchmark `κ₀` after
  every aggregate transition, the bond price is at least the as-if price
  (more risk lowers interest rates; a monotonicity statement).
* `countercyclical_ge`: if the highest-valuation household's risk deviates
  from its benchmark by `d(g')` with `Σ_{g'} P g g' (Y(g')/Y(g))^{-σ} d(g') ≥ 0`
  (when `d` has conditional mean zero this is `Cov(m, d) ≥ 0`: risk rises in
  transitions with high marginal utility, i.e. low aggregate income), the bond
  price is at least the as-if price.
* `no_risk`: if `κ ≡ 1` (for instance, no idiosyncratic risk) the price is
  exactly the representative-agent price.

**Scope.** Finite states, CRRA utility, zero liquidity and no borrowing, so
equilibrium consumption is income. The price is a maximum over all
idiosyncratic states, which presumes they all have positive mass; shares are
not required to average to one (only pricing is studied), which matters for
interpreting `s` as an income share when `T` is cyclical. The amplification
results of Ravn–Sterk, Acharya–Dogra and Bilbiie (compounding in the Euler
equation) are not formalised. Werning's positive-liquidity as-if result
along deterministic aggregate paths is `Bridges/Representative/WerningLiquidity`;
the full aggregate-demand characterisation is not formalised. The
idiosyncratic factor is in levels of shares, so it does not depend on `Y`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Econ

namespace Werning

open Finset Real

/-- An endowment economy with aggregate and idiosyncratic income risk. -/
structure Economy (G E : Type*) [Fintype G] [Fintype E] where
  /-- Discount factor. -/
  β : ℝ
  /-- Coefficient of relative risk aversion. -/
  σ : ℝ
  /-- Aggregate income. -/
  Y : G → ℝ
  /-- Aggregate transition probabilities. -/
  P : G → G → ℝ
  /-- Income share in each idiosyncratic state. -/
  s : E → ℝ
  /-- Idiosyncratic transition probabilities, given the aggregate transition. -/
  T : G → G → E → E → ℝ
  β_pos : 0 < β
  σ_pos : 0 < σ
  Y_pos : ∀ g, 0 < Y g
  s_pos : ∀ e, 0 < s e
  P_nonneg : ∀ g g', 0 ≤ P g g'
  P_sum : ∀ g, ∑ g', P g g' = 1
  T_nonneg : ∀ g g' e e', 0 ≤ T g g' e e'
  T_sum : ∀ g g' e, ∑ e', T g g' e e' = 1

variable {G E : Type*} [Fintype G] [Fintype E] (M : Economy G E)

namespace Economy

/-- Marginal utility `u'(c) = c^{-σ}`. -/
noncomputable def up (c : ℝ) : ℝ := c ^ (-M.σ)

/-- Valuation of a one-period bond by a household in `(g, e)` that consumes
its income: `β E[u'(c') | g, e] / u'(c)`. -/
noncomputable def v (g : G) (e : E) : ℝ :=
  M.β * ∑ g', M.P g g' * ∑ e', M.T g g' e e' * M.up (M.Y g' * M.s e') / M.up (M.Y g * M.s e)

/-- `q` is a zero-liquidity equilibrium bond price in aggregate state `g`:
nobody wants to save at `q`, and the household valuing bonds most is
indifferent. -/
def IsZLPrice (g : G) (q : ℝ) : Prop := (∀ e, M.v g e ≤ q) ∧ ∃ e, M.v g e = q

/-- The zero-liquidity bond price `q(g) = max_e v(g, e)`. -/
noncomputable def q [Nonempty E] (g : G) : ℝ := univ.sup' univ_nonempty (M.v g)

theorem isZLPrice_iff [Nonempty E] (g : G) (p : ℝ) : M.IsZLPrice g p ↔ p = M.q g := by
  constructor
  · rintro ⟨hle, e, he⟩
    refine le_antisymm ?_ ((sup'_le_iff _ _).2 fun e _ => hle e)
    rw [← he]; exact le_sup' (M.v g) (mem_univ e)
  · rintro rfl
    refine ⟨fun e => le_sup' (M.v g) (mem_univ e), ?_⟩
    obtain ⟨e, -, he⟩ := exists_mem_eq_sup' univ_nonempty (M.v g)
    exact ⟨e, he.symm⟩

/-- Idiosyncratic marginal-utility factor `κ(g, g', e) = E[(s(e')/s(e))^{-σ}]`. -/
noncomputable def κ (g g' : G) (e : E) : ℝ := ∑ e', M.T g g' e e' * (M.s e' / M.s e) ^ (-M.σ)

/-- The representative-agent bond price `β E[(Y'/Y)^{-σ}]`. -/
noncomputable def qRA (g : G) : ℝ := M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ)

theorem up_ratio (g g' : G) (e e' : E) :
    M.up (M.Y g' * M.s e') / M.up (M.Y g * M.s e) =
      (M.Y g' / M.Y g) ^ (-M.σ) * (M.s e' / M.s e) ^ (-M.σ) := by
  have h1 := M.Y_pos g; have h2 := M.Y_pos g'; have h3 := M.s_pos e; have h4 := M.s_pos e'
  unfold up
  rw [div_rpow h2.le h1.le, div_rpow h4.le h3.le, mul_rpow h2.le h4.le, mul_rpow h1.le h3.le]
  field_simp

/-- Decomposition of the valuation into aggregate and idiosyncratic factors. -/
theorem v_eq (g : G) (e : E) :
    M.v g e = M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) * M.κ g g' e := by
  unfold v κ
  congr 1
  refine sum_congr rfl fun g' _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun e' _ => ?_
  rw [mul_div_assoc, M.up_ratio]
  ring

/-- **Werning's as-if result.** If the idiosyncratic factor does not depend on
the aggregate state or transition, the zero-liquidity bond price satisfies the
representative-agent Euler equation with discount factor `β̂ = β max_e κ(e)`:
`q(g) = (max_e κ(e)) · β E[(Y'/Y)^{-σ}]`. -/
theorem as_if [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, M.κ g g' e = κ₀ e) (g : G) :
    M.q g = univ.sup' univ_nonempty κ₀ * M.qRA g := by
  have hv : ∀ e, M.v g e = κ₀ e * M.qRA g := fun e => by
    rw [M.v_eq, qRA]
    simp only [hκ, mul_sum]
    exact sum_congr rfl fun g' _ => by ring
  have hRA : 0 ≤ M.qRA g := mul_nonneg M.β_pos.le (sum_nonneg fun g' _ =>
    mul_nonneg (M.P_nonneg g g') (rpow_nonneg (div_pos (M.Y_pos g') (M.Y_pos g)).le _))
  unfold q
  simp only [hv]
  obtain ⟨e₀, -, he₀⟩ := exists_mem_eq_sup' univ_nonempty κ₀
  rw [he₀]
  refine le_antisymm ((sup'_le_iff _ _).2 fun e _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_right (he₀ ▸ le_sup' κ₀ (mem_univ e)) hRA
  · exact le_sup' (fun e => κ₀ e * M.qRA g) (mem_univ e₀)

/-- Acyclical idiosyncratic risk: `T` does not depend on the aggregate
transition. -/
theorem as_if_of_acyclical [Nonempty E] (T₀ : E → E → ℝ) (hT : ∀ g g', M.T g g' = T₀) (g : G) :
    M.q g = univ.sup' univ_nonempty (fun e => ∑ e', T₀ e e' * (M.s e' / M.s e) ^ (-M.σ)) *
      M.qRA g :=
  M.as_if _ (fun g g' e => by simp only [κ, hT]) g

/-- If `κ ≡ 1` (for instance, without idiosyncratic risk) the bond price is the
representative-agent price. -/
theorem no_risk [Nonempty E] (hκ : ∀ g g' e, M.κ g g' e = 1) (g : G) : M.q g = M.qRA g := by
  rw [M.as_if (fun _ => 1) hκ g, sup'_const, one_mul]

/-- **Incomplete markets raise the effective discount factor**: with
`κ g g' e = κ₀ e`, `max_e κ₀(e) ≥ 1`, so `β̂ ≥ β`. -/
theorem betaHat_ge [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, M.κ g g' e = κ₀ e) [Nonempty G] :
    1 ≤ univ.sup' univ_nonempty κ₀ := by
  obtain ⟨g⟩ := ‹Nonempty G›
  -- the household with the largest share
  obtain ⟨e₀, -, he₀⟩ := exists_mem_eq_sup' univ_nonempty M.s
  have hmax : ∀ e, M.s e ≤ M.s e₀ := fun e => he₀ ▸ le_sup' M.s (mem_univ e)
  refine le_trans ?_ (le_sup' κ₀ (mem_univ e₀))
  rw [← hκ g g e₀, κ, ← M.T_sum g g e₀]
  refine sum_le_sum fun e' _ => ?_
  have hr : M.s e' / M.s e₀ ≤ 1 := (div_le_one (M.s_pos e₀)).2 (hmax e')
  have := one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos (M.s_pos e') (M.s_pos e₀)) hr
    (neg_nonpos.2 M.σ_pos.le)
  nlinarith [M.T_nonneg g g e₀ e']

/-- **Strictly**: if the household with the largest share can move, with
positive probability, to a strictly smaller share, then `β̂ > β`. -/
theorem betaHat_gt [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, M.κ g g' e = κ₀ e) [Nonempty G]
    (hfall : ∀ e₀, (∀ e, M.s e ≤ M.s e₀) → ∃ e', M.s e' < M.s e₀ ∧
      ∀ g g', 0 < M.T g g' e₀ e') :
    1 < univ.sup' univ_nonempty κ₀ := by
  obtain ⟨g⟩ := ‹Nonempty G›
  obtain ⟨e₀, -, he₀⟩ := exists_mem_eq_sup' univ_nonempty M.s
  have hmax : ∀ e, M.s e ≤ M.s e₀ := fun e => he₀ ▸ le_sup' M.s (mem_univ e)
  obtain ⟨e₁, hlt, hpos⟩ := hfall e₀ hmax
  refine lt_of_lt_of_le ?_ (le_sup' κ₀ (mem_univ e₀))
  rw [← hκ g g e₀, κ, ← M.T_sum g g e₀]
  refine sum_lt_sum (fun e' _ => ?_) ⟨e₁, mem_univ _, ?_⟩
  · have hr : M.s e' / M.s e₀ ≤ 1 := (div_le_one (M.s_pos e₀)).2 (hmax e')
    have := one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos (M.s_pos e') (M.s_pos e₀)) hr
      (neg_nonpos.2 M.σ_pos.le)
    nlinarith [M.T_nonneg g g e₀ e']
  · have hr : M.s e₁ / M.s e₀ < 1 := (div_lt_one (M.s_pos e₀)).2 hlt
    have := one_lt_rpow_of_pos_of_lt_one_of_neg (div_pos (M.s_pos e₁) (M.s_pos e₀)) hr
      (neg_lt_zero.2 M.σ_pos)
    nlinarith [hpos g g]

/-- **More risk.** If idiosyncratic risk is at least its acyclical benchmark
`κ₀` after every aggregate transition, the bond price is at least the as-if
price (interest rates are lower than in the as-if economy). -/
theorem more_risk_ge [Nonempty E] (κ₀ : E → ℝ) (hκ : ∀ g g' e, κ₀ e ≤ M.κ g g' e) (g : G) :
    univ.sup' univ_nonempty κ₀ * M.qRA g ≤ M.q g := by
  obtain ⟨e₀, -, he₀⟩ := exists_mem_eq_sup' univ_nonempty κ₀
  rw [he₀]
  refine le_trans ?_ (le_sup' (M.v g) (mem_univ e₀))
  rw [M.v_eq, qRA]
  have e : κ₀ e₀ * (M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ)) =
      M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) * κ₀ e₀ := by
    rw [← sum_mul]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun g' _ => ?_) M.β_pos.le
  have : 0 ≤ M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) :=
    mul_nonneg (M.P_nonneg g g') (rpow_nonneg (div_pos (M.Y_pos g') (M.Y_pos g)).le _)
  exact mul_le_mul_of_nonneg_left (hκ g g' e₀) this

/-- **Countercyclical risk.** Let `e₀` maximise the benchmark factor `κ₀`, and
let its factor after the transition `g → g'` be `κ₀(e₀) + d(g')`. If
`Σ_{g'} P g g' (Y(g')/Y(g))^{-σ} d(g') ≥ 0` (with `Σ P d = 0`, a nonnegative
covariance between marginal utility growth and risk), the bond price is at
least the as-if price `β max κ₀ E[(Y'/Y)^{-σ}]`. The covariance reading needs
`κ₀(e₀)` to be the conditional mean of `κ(g, ·, e₀)`, so the comparison is
state by state; the mean-zero condition is not a hypothesis because the bound
holds without it. -/
theorem countercyclical_ge [Nonempty E] (κ₀ : E → ℝ) {e₀ : E} (he₀ : ∀ e, κ₀ e ≤ κ₀ e₀) (g : G)
    (d : G → ℝ) (hd : ∀ g', M.κ g g' e₀ = κ₀ e₀ + d g')
    (hcov : 0 ≤ ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) * d g') :
    univ.sup' univ_nonempty κ₀ * M.qRA g ≤ M.q g := by
  have hs : univ.sup' univ_nonempty κ₀ = κ₀ e₀ :=
    le_antisymm ((sup'_le_iff _ _).2 fun e _ => he₀ e) (le_sup' κ₀ (mem_univ e₀))
  rw [hs]
  refine le_trans ?_ (le_sup' (M.v g) (mem_univ e₀))
  rw [M.v_eq, qRA]
  simp only [hd, mul_add, sum_add_distrib]
  have e : κ₀ e₀ * (M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ)) =
      M.β * ∑ g', M.P g g' * (M.Y g' / M.Y g) ^ (-M.σ) * κ₀ e₀ := by
    rw [← sum_mul]; ring
  rw [e]
  nlinarith [mul_nonneg M.β_pos.le hcov]

end Economy

/-- A non-vacuity witness: aggregate income `1` or `2` (persistence `0.9`),
idiosyncratic shares `1/2` or `3/2` drawn i.i.d., `β = 0.95`, `σ = 2`. -/
noncomputable def example₁ : Economy (Fin 2) (Fin 2) where
  β := 19 / 20
  σ := 2
  Y := ![1, 2]
  P := fun g g' => if g = g' then 9 / 10 else 1 / 10
  s := ![1 / 2, 3 / 2]
  T := fun _ _ _ _ => 1 / 2
  β_pos := by norm_num
  σ_pos := by norm_num
  Y_pos := fun g => by fin_cases g <;> norm_num
  s_pos := fun e => by fin_cases e <;> norm_num
  P_nonneg := fun _ _ => by split_ifs <;> norm_num
  P_sum := fun g => by fin_cases g <;> norm_num [Fin.sum_univ_two]
  T_nonneg := fun _ _ _ _ => by norm_num
  T_sum := fun _ _ _ => by norm_num [Fin.sum_univ_two]

/-- In `example₁` the as-if result applies, and the effective discount factor
is strictly above `β`. -/
theorem example₁_as_if (g : Fin 2) :
    example₁.q g = univ.sup' univ_nonempty
      (fun e => ∑ e', (1 / 2 : ℝ) * (example₁.s e' / example₁.s e) ^ (-example₁.σ)) *
      example₁.qRA g ∧
    1 < univ.sup' univ_nonempty
      (fun e => ∑ e', (1 / 2 : ℝ) * (example₁.s e' / example₁.s e) ^ (-example₁.σ)) := by
  refine ⟨example₁.as_if_of_acyclical (fun _ _ => 1 / 2) (fun _ _ => rfl) g, ?_⟩
  refine example₁.betaHat_gt _ (fun g g' e => rfl) fun e₀ hmax => ?_
  have h1 : e₀ = 1 := by
    have := hmax 1
    fin_cases e₀
    · simp [example₁] at this; norm_num at this
    · rfl
  subst h1
  exact ⟨0, by simp [example₁]; norm_num, fun _ _ => by simp [example₁]⟩

end Werning

end Econ
