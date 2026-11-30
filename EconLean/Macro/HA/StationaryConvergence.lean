/-
# Convergence to the stationary wealth distribution in the Aiyagari example

Hopenhayn–Prescott (1992, Theorem 2); Stokey–Lucas–Prescott Thm 12.12;
Aiyagari (1994); Ljungqvist–Sargent ch. 18.

`StationaryUnique` shows that in the Aiyagari economy `slackEconomy` the
transition kernel of the optimal savings policy is monotone and mixes
(`slack_mixing`: splitting with `N = 321`, `δ = (9/10)^321`), so the stationary
wealth distribution is unique. `MonotoneConvergence` turns the same two
facts into convergence. Hence:

**Convergence at every interest rate** (`slack_convergence`). For every
interest rate in the bracket, every stationary distribution `π`, and every
initial joint distribution `μ` of wealth and employment, after `n` periods
* every measurable upper set has probability within `(1 - δ)^⌊n/321⌋` of its
  stationary probability, and
* aggregate wealth `∫ a d(μ Kⁿ)` is within `k̄ (1 - δ)^⌊n/321⌋` of its
  stationary level.

**Stability of the equilibrium distribution** (`slack_equilibrium_stable`).
At the equilibrium interest rate of `slack_equilibrium_unique`, from *every*
initial wealth distribution, the distribution converges to `π` on upper sets
and aggregate household wealth converges to the
firm's capital demand `L k(r)`: the stationary equilibrium is the long-run
outcome of the household block at the equilibrium prices.

**Scope.** Prices are held at their stationary-equilibrium values: this is
stability of the cross-sectional distribution, not of the general-equilibrium
transition path (along which `r` would move with aggregate capital). The rate
`(1 - (9/10)^321)^⌊n/321⌋` is a valid bound but very slow, an artefact of the
crude splitting estimate.
-/
module

public import EconLean.Macro.HA.StationaryUnique
public import EconLean.Macro.DP.MonotoneConvergence

@[expose] public section

namespace Econ

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace AiyagariEconomy

/-- **Convergence of the wealth distribution in the Aiyagari example**: in
`slackEconomy`, at every interest rate `r` of the bracket, for every
stationary distribution `π` of the optimal policy's chain and every initial
distribution `μ`, after `n` periods every measurable upper set `U` of states
(componentwise order on `(a, z)`) has probability within
`(1 - (9/10)^321)^⌊n/321⌋` of `π(U)`, and aggregate wealth is within
`k̄ (1 - (9/10)^321)^⌊n/321⌋` of `∫ a dπ`. -/
theorem slack_convergence (r : Icc slackEconomy.rlo slackEconomy.rhi)
    (g : slackEconomy.household.S × Fin 2 → slackEconomy.household.S) (hg : Measurable g)
    (hpol : ∀ s, (slackEconomy.household.slice r).toStochDynProg.policy s = {g s})
    (π μ : ProbabilityMeasure (slackEconomy.household.S × Fin 2))
    (hπ : Kernel.Invariant (policyKernel slackEconomy.Q g hg) π) (n : ℕ) :
    (∀ U, IsUpperSet U → MeasurableSet U →
      |(iterComp (policyKernel slackEconomy.Q g hg) μ n).real U - (π : Measure _).real U| ≤
        (1 - (9 / 10 : ℝ) ^ 321) ^ (n / 321)) ∧
    |∫ s, slackEconomy.household.assets s ∂(iterComp (policyKernel slackEconomy.Q g hg) μ n) -
        ∫ s, slackEconomy.household.assets s ∂(π : Measure _)| ≤
      slackEconomy.kbar * (1 - (9 / 10 : ℝ) ^ 321) ^ (n / 321) := by
  let M := slackEconomy.household.slice r
  have : IsMarkovKernel (policyKernel slackEconomy.Q g hg) :=
    isMarkovKernel_policyKernel M.Q_nonneg M.Q_sum g hg
  obtain ⟨hmk, c, hlo, hhi⟩ := slack_mixing r g hg hpol
  refine ⟨fun U hU hUm => monotone_convergence hmk (measurableSet_Iic_prod c) hlo hhi hπ μ n
    hU hUm, ?_⟩
  exact monotone_convergence_integral hmk (measurableSet_Iic_prod c) hlo hhi hπ μ n
    (f := fun s => slackEconomy.household.assets s) (fun _ _ h => h.1)
    slackEconomy.household.assets.continuous.measurable (m := 0) slackEconomy.kbar_pos.le
    (fun s => s.1.2.1) (fun s => by rw [zero_add]; exact s.1.2.2)

/-- **Stability of the Aiyagari stationary equilibrium distribution**: there
are an equilibrium interest rate `r`, the optimal policy `g` and the unique
stationary distribution `π` at `r` (with capital-market clearing
`∫ a dπ = L k(r)`, as in `slack_equilibrium_unique`), such that from every
initial distribution `μ` of wealth and employment, at the prices `r`, the
probability of every measurable upper set of states converges to its value
under `π`, and aggregate household wealth converges to the capital demand
`L k(r)`. -/
theorem slack_equilibrium_stable :
    ∃ r : Icc slackEconomy.rlo slackEconomy.rhi,
    ∃ (g : slackEconomy.household.S × Fin 2 → slackEconomy.household.S) (hg : Measurable g)
      (π : ProbabilityMeasure (slackEconomy.household.S × Fin 2)),
      (∀ s, (slackEconomy.household.slice r).toStochDynProg.policy s = {g s}) ∧
      Kernel.Invariant (policyKernel slackEconomy.Q g hg) π ∧
      (∀ π' : ProbabilityMeasure (slackEconomy.household.S × Fin 2),
        Kernel.Invariant (policyKernel slackEconomy.Q g hg) π' → π' = π) ∧
      ∫ s, slackEconomy.household.assets s ∂(π : Measure (slackEconomy.household.S × Fin 2)) =
        slackEconomy.firm.capDemand slackEconomy.L r ∧
      ∀ μ : ProbabilityMeasure (slackEconomy.household.S × Fin 2),
        (∀ U, IsUpperSet U → MeasurableSet U →
          Tendsto (fun n => (iterComp (policyKernel slackEconomy.Q g hg) μ n).real U) atTop
            (𝓝 ((π : Measure (slackEconomy.household.S × Fin 2)).real U))) ∧
        Tendsto (fun n => ∫ s, slackEconomy.household.assets s
            ∂(iterComp (policyKernel slackEconomy.Q g hg) μ n))
          atTop (𝓝 (slackEconomy.firm.capDemand slackEconomy.L r)) := by
  obtain ⟨r, g, hg, π, hpol, hinv, huniq, hcap, -⟩ := slack_equilibrium_unique
  refine ⟨r, g, hg, π, hpol, hinv, huniq, hcap, fun μ => ⟨fun U hU hUm => ?_, ?_⟩⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_pow_div_of_splitting (N := 321) (by norm_num)
        (by positivity : (0 : ℝ) < (9 / 10) ^ 321) (pow_le_one₀ (by norm_num) (by norm_num))))
    rw [Real.dist_eq]
    exact (slack_convergence r g hg hpol π μ hinv n).1 U hU hUm
  rw [← hcap]
  have hr : Tendsto (fun n : ℕ => slackEconomy.kbar * (1 - (9 / 10 : ℝ) ^ 321) ^ (n / 321))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_of_splitting (N := 321) (by norm_num)
      (by positivity : (0 : ℝ) < (9 / 10) ^ 321)
      (pow_le_one₀ (by norm_num) (by norm_num))).const_mul slackEconomy.kbar
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)
  rw [Real.dist_eq]
  exact (slack_convergence r g hg hpol π μ hinv n).2

end AiyagariEconomy

end Econ
