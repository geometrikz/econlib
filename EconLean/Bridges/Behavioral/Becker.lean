/-
# Becker's irrational consumers: the law of demand without rationality

Becker, "Irrational behavior and economic theory", J. Polit. Econ. 70 (1962);
PLAN.md §7.2, bridge B6 (behavioral choice → aggregate behavior) and B1
(heterogeneous → representative agent).

Becker's point: the downward-sloping market demand curve does not need
rational consumers; the budget constraint does most of the work. We formalize
the cleanest version. (Some behavioural restriction is still needed: here it
is symmetry of the random shares across goods. If shares may tilt with prices
without restriction, expected demand can slope up.)

**Share rules.** A consumer follows a *share rule* `σ` if she spends the
fraction `σ i` of her money income `w` on good `i` (`shareDemand`). A share
rule that is **fixed** across prices is behaviourally the Cobb–Douglas demand
with exponents `σ` (MWG Ex. 3.D.1), so it is rationalizable: the results on
fixed share rules (compensated law, aggregation) are classical Cobb–Douglas
facts, recorded here because they are what Becker's argument reduces to.

**Becker's irrational consumer** draws her shares at random, afresh at each
price: at prices `p` the share vector has distribution `ν p`, and the family
`ν` may depend on prices arbitrarily. Individual choices then need not satisfy
WARP. The genuinely "irrational" result is `integral_shareDemand_family`: as
long as each `ν p` is symmetric across goods, expected demand is the
Cobb–Douglas demand `w / (n pᵢ)` with equal exponents, so it slopes down.

**Results.**
* `cost_shareDemand`: the budget is exhausted.
* `compensated_law_shareDemand`: every share-rule consumer obeys the
  **compensated law of demand** (MWG Prop. 2.F.1): after a Slutsky-compensated
  price change `(p' − p) · (x' − x) ≤ 0`. The proof is Cauchy–Schwarz,
  `(Σ σ r)(Σ σ / r) ≥ 1` for the price relatives `r = p' / p`.
* `aggDemand_eq_cdDemand`, `demand_aggDemand`: a finite population of
  share-rule consumers has the aggregate demand of a single **Cobb–Douglas
  representative consumer** with the income-weighted average shares as
  exponents and total income as wealth, whenever every good gets a positive
  average share (Gorman-type exact aggregation, bridge B1).
* `aggDemand_strictAnti`: aggregate demand for a good falls strictly in its own
  price.
* `integral_share`, `integral_shareDemand`: Becker's **random consumer**. If
  shares are drawn from any distribution on the simplex that is symmetric
  across goods (e.g. a uniform point on the budget plane, whose share vector is
  uniform on the simplex), the expected share of each good is `1 / n` and
  expected demand is `w / (n pᵢ)`: the Cobb–Douglas demand with equal
  exponents. `integral_shareDemand_family` lets the distribution vary with
  prices (bridge B6).

**Scope.** Money income is fixed (no endowment effects), and individual
incomes are only required to have positive total (the aggregation results are
meant for `w a ≥ 0`). The compensated law is stated in its weak form `≤ 0`
(the strict form for `x' ≠ x` also holds but is not stated). The random
consumer result is about the expected demand of one consumer; no law of large
numbers for a large market is formalized. Becker's "inert" consumers (who
stay near past choices) are not covered. The link from a uniform point on the
budget plane to a uniform share vector (a linear image) is not formalized; the
symmetric-distribution theorems are stated directly for the share vector.
-/
module

public import EconLean.GE.CobbDouglas
public import EconLean.Bridges.Aggregation.LawOfDemand
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace Econ

namespace Becker

open Finset MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- A **share rule**: nonnegative budget shares summing to one. -/
def IsShare (σ : ι → ℝ) : Prop := (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1

/-- Demand of a consumer following the share rule `σ` with money income `w`:
`xᵢ = σᵢ w / pᵢ`. -/
noncomputable def shareDemand (σ p : ι → ℝ) (w : ℝ) : ι → ℝ := fun i => σ i * w / p i

/-- **The budget is exhausted.** -/
theorem cost_shareDemand {σ p : ι → ℝ} (hσ : IsShare σ) (hp : PositivePrices p) (w : ℝ) :
    cost p (shareDemand σ p w) = w := by
  unfold cost shareDemand
  have : ∀ i, p i * (σ i * w / p i) = σ i * w := fun i => by field_simp [(hp i).ne']
  simp only [this, ← sum_mul, hσ.2, one_mul]

/-- Cauchy–Schwarz for price relatives: `(Σ σ r)(Σ σ / r) ≥ 1`. -/
theorem one_le_sum_mul_sum {σ r : ι → ℝ} (hσ : IsShare σ) (hr : ∀ i, 0 < r i) :
    1 ≤ (∑ i, σ i * r i) * ∑ i, σ i / r i := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (σ i * r i))
    (fun i => Real.sqrt (σ i / r i))
  have e1 : ∀ i, Real.sqrt (σ i * r i) * Real.sqrt (σ i / r i) = σ i := fun i => by
    rw [← Real.sqrt_mul (mul_nonneg (hσ.1 i) (hr i).le)]
    have : σ i * r i * (σ i / r i) = σ i ^ 2 := by field_simp [(hr i).ne']
    rw [this, Real.sqrt_sq (hσ.1 i)]
  have e2 : ∀ i, Real.sqrt (σ i * r i) ^ 2 = σ i * r i := fun i =>
    Real.sq_sqrt (mul_nonneg (hσ.1 i) (hr i).le)
  have e3 : ∀ i, Real.sqrt (σ i / r i) ^ 2 = σ i / r i := fun i =>
    Real.sq_sqrt (div_nonneg (hσ.1 i) (hr i).le)
  simp only [e1, e2, e3, hσ.2, one_pow] at h
  exact h

/-- **The compensated law of demand for a fixed share-rule (Cobb–Douglas)
consumer** (cf. MWG Prop. 2.F.1). Move prices from `p` to `p'` and compensate income to
`w' = p' · x(p, w)`, so the old bundle stays just affordable. Then
`(p' − p) · (x(p', w') − x(p, w)) ≤ 0`. -/
theorem compensated_law_shareDemand {σ p p' : ι → ℝ} (hσ : IsShare σ) (hp : PositivePrices p)
    (hp' : PositivePrices p') {w : ℝ} (hw : 0 ≤ w) :
    cost (p' - p) (shareDemand σ p' (cost p' (shareDemand σ p w)) - shareDemand σ p w) ≤ 0 := by
  set w' := cost p' (shareDemand σ p w)
  have hw' : w' = w * ∑ i, σ i * (p' i / p i) := by
    simp only [w', cost, shareDemand, mul_sum]
    exact sum_congr rfl fun i _ => by field_simp [(hp i).ne']
  have e : cost (p' - p) (shareDemand σ p' w' - shareDemand σ p w) =
      w - w' * ∑ i, σ i / (p' i / p i) := by
    have h1 := cost_shareDemand hσ hp' w'
    have h2 := cost_shareDemand hσ hp w
    have h3 : cost p (shareDemand σ p' w') = w' * ∑ i, σ i / (p' i / p i) := by
      simp only [cost, shareDemand, mul_sum]
      exact sum_congr rfl fun i _ => by field_simp [(hp i).ne', (hp' i).ne']
    have hlin : cost (p' - p) (shareDemand σ p' w' - shareDemand σ p w) =
        cost p' (shareDemand σ p' w') - cost p' (shareDemand σ p w) -
          cost p (shareDemand σ p' w') + cost p (shareDemand σ p w) := by
      simp only [cost, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hlin, h1, h2, h3]
    ring
  rw [e, hw']
  have := one_le_sum_mul_sum hσ (r := fun i => p' i / p i) fun i => div_pos (hp' i) (hp i)
  nlinarith

variable {A : Type*} [Fintype A]

/-- Aggregate demand of a population `A` of share-rule consumers with shares
`σ a` and money incomes `w a`. -/
noncomputable def aggDemand (σ : A → ι → ℝ) (w : A → ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i => ∑ a, shareDemand (σ a) p (w a) i

/-- The income-weighted average share of good `i`. -/
noncomputable def avgShare (σ : A → ι → ℝ) (w : A → ℝ) : ι → ℝ :=
  fun i => (∑ a, σ a i * w a) / ∑ a, w a

theorem sum_avgShare {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hW : 0 < ∑ a, w a) : ∑ i, avgShare σ w i = 1 := by
  unfold avgShare
  rw [← sum_div, sum_comm]
  simp only [← sum_mul, (hσ _).2, one_mul]
  exact div_self hW.ne'

/-- **Aggregate demand is Cobb–Douglas.** A population of share-rule consumers
demands in aggregate exactly what one Cobb–Douglas consumer with exponents the
average shares and wealth the total income would. -/
theorem aggDemand_eq_cdDemand {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hW : 0 < ∑ a, w a) (p : ι → ℝ) :
    aggDemand σ w p = cdDemand (avgShare σ w) p (∑ a, w a) := by
  funext i
  unfold aggDemand cdDemand shareDemand
  rw [sum_avgShare hσ hW, one_mul]
  unfold avgShare
  rw [← sum_div]
  field_simp

/-- **A Cobb–Douglas representative consumer** (exact aggregation, bridge B1).
If every good receives a positive average share, the aggregate demand of the
share-rule population is the (unique) Walrasian demand of the Cobb–Douglas
consumer with exponents the average shares, at total income. -/
theorem demand_aggDemand [Nonempty ι] {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hW : 0 < ∑ a, w a) (hpos : ∀ i, 0 < avgShare σ w i) {p : ι → ℝ} (hp : PositivePrices p) :
    demand (prefOf (cobbDouglas (avgShare σ w))) p (∑ a, w a) = {aggDemand σ w p} := by
  rw [aggDemand_eq_cdDemand hσ hW, demand_cobbDouglas hpos hp hW]

omit [Fintype ι] in
/-- **Market demand slopes down** in the own price whenever some income is
spent on the good. -/
theorem aggDemand_strictAnti {σ : A → ι → ℝ} {w : A → ℝ} (i : ι)
    (hpos : 0 < ∑ a, σ a i * w a) {p p' : ι → ℝ} (hp : 0 < p i) (hlt : p i < p' i) :
    aggDemand σ w p' i < aggDemand σ w p i := by
  unfold aggDemand shareDemand
  rw [← sum_div, ← sum_div]
  exact div_lt_div_of_pos_left hpos hp hlt

/-- **The compensated law of demand for the population**: with every consumer
compensated, aggregate demand moves against the price change. -/
theorem compensated_law_aggDemand {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hw : ∀ a, 0 ≤ w a) {p p' : ι → ℝ} (hp : PositivePrices p) (hp' : PositivePrices p') :
    cost (p' - p) (aggDemand σ (fun a => cost p' (shareDemand (σ a) p (w a))) p' -
      aggDemand σ w p) ≤ 0 := by
  have e : cost (p' - p) (aggDemand σ (fun a => cost p' (shareDemand (σ a) p (w a))) p' -
      aggDemand σ w p) = ∑ a, cost (p' - p)
        (shareDemand (σ a) p' (cost p' (shareDemand (σ a) p (w a))) -
          shareDemand (σ a) p (w a)) := by
    simp only [cost, aggDemand, Pi.sub_apply, ← sum_sub_distrib, mul_sum]
    rw [sum_comm]
  rw [e]
  exact sum_nonpos fun a _ => compensated_law_shareDemand (hσ a) hp hp' (hw a)

/-! ### Becker's random consumer -/

theorem share_le_one {σ : ι → ℝ} (hσ : IsShare σ) (i : ι) : σ i ≤ 1 := by
  rw [← hσ.2]
  exact single_le_sum (fun j _ => hσ.1 j) (mem_univ i)

theorem integrable_share (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ σ ∂ν, IsShare σ) (i : ι) : Integrable (fun σ : ι → ℝ => σ i) ν := by
  refine Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1 ?_
  filter_upwards [hs] with σ hσ
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hσ.1 i], share_le_one hσ i⟩

/-- **Expected shares of a symmetric random consumer.** If the share vector is
drawn from a distribution on the simplex that is invariant under permuting the
goods, each good's expected share is `1 / n`. -/
theorem integral_share (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ σ ∂ν, IsShare σ)
    (hsym : ∀ e : Equiv.Perm ι, ν.map (fun σ : ι → ℝ => σ ∘ e) = ν) (i : ι) :
    ∫ σ, σ i ∂ν = 1 / Fintype.card ι := by
  classical
  have hmeas : ∀ e : Equiv.Perm ι, Measurable fun σ : ι → ℝ => σ ∘ e := fun e =>
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  have heq : ∀ j, ∫ σ, σ j ∂ν = ∫ σ, σ i ∂ν := fun j => by
    have := hsym (Equiv.swap i j)
    conv_lhs => rw [← this]
    rw [integral_map (hmeas _).aemeasurable (continuous_apply j).aestronglyMeasurable]
    simp [Equiv.swap_apply_right]
  have hsum : ∑ j, ∫ σ, σ j ∂ν = 1 := by
    rw [← integral_finsetSum _ fun j _ => integrable_share ν hs j]
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by filter_upwards [hs] with σ hσ; exact hσ.2)]
    simp
  simp only [heq, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hsum; exact absurd hsum zero_ne_one
    · exact_mod_cast h
  field_simp
  linarith

/-- **Becker's random consumer has Cobb–Douglas expected demand**: expected
demand for good `i` is `w / (n pᵢ)`, the demand of the Cobb–Douglas consumer
with equal exponents. -/
theorem integral_shareDemand (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ σ ∂ν, IsShare σ)
    (hsym : ∀ e : Equiv.Perm ι, ν.map (fun σ : ι → ℝ => σ ∘ e) = ν) (p : ι → ℝ) (w : ℝ)
    (i : ι) :
    ∫ σ, shareDemand σ p w i ∂ν = cdDemand (fun _ => 1) p w i := by
  unfold shareDemand cdDemand
  rw [integral_div, integral_mul_const, integral_share ν hs hsym i]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **Becker's impulsive consumers** (bridge B6). Let the share vector be drawn
afresh at each price vector `p`, from a distribution `ν p` that may depend on
prices in any way, as long as each `ν p` lies on the simplex and is symmetric
across goods. Then expected demand at every price is the Cobb–Douglas demand
with equal exponents, `w / (n pᵢ)` (for `w > 0` this falls in the own price,
as `aggDemand_strictAnti` shows for Cobb–Douglas demand), although the
individual's realised choices need not satisfy any rationality axiom. -/
theorem integral_shareDemand_family (ν : (ι → ℝ) → Measure (ι → ℝ))
    [∀ p, IsProbabilityMeasure (ν p)] (hs : ∀ p, ∀ᵐ σ ∂ν p, IsShare σ)
    (hsym : ∀ p, ∀ e : Equiv.Perm ι, (ν p).map (fun σ : ι → ℝ => σ ∘ e) = ν p) (w : ℝ) :
    (fun p i => ∫ σ, shareDemand σ p w i ∂ν p) = fun p => cdDemand (fun _ => 1) p w := by
  funext p i
  exact integral_shareDemand (ν p) (hs p) (hsym p) p w i

end Becker

end Econ
