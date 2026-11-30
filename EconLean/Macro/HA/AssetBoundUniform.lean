/-
# A uniform endogenous asset bound across interest rates

Extends `Macro/HA/AssetBound`, whose Aiyagari result `household_cap_slack`
holds at one interest rate `r` with a bound `A` depending on `r`.

**Result.** `AiyagariEconomy.risky_cap_slack_uniform`: in the risky Aiyagari
economy `riskyEconomy` (`u = √c`, `β = 1/2`, i.i.d. efficiency units in
`{0, 2}`, cap `k̄ = 50`, Cobb–Douglas firm, `r ∈ [1/10, 1/5]`), the single
bound `A = 40` works at **every** admissible interest rate: at every
`r ∈ [1/10, 1/5]`, households with assets `a ≥ 40` decumulate, saving stays
strictly below the cap, and every stationary distribution lives on `[0, 40]`.
`risky_cap_slack_uniform_exists` adds that at every such `r`
a continuous optimal policy and a stationary distribution exist, extending
`risky_cap_slack` (which is stated at `r = 1/10` only).

**Why it is uniform.** The wage `w(r) = 1 / (4 (r + 1/10))` is at most `5/4`
on the interval, so income is at most `ȳ = 5/2`; `β (1 + r) ≤ 3/5`, so the
Euler gap threshold `ȳ / (1 - (β(1+r))²) ≤ 125/32 < 4 = C*`; and
`C* ≤ r A` because `r ≥ 1/10`.

**Scope.**
* This is a property of one witness economy, not a general theorem for all
  Aiyagari economies. Income is i.i.d.
* It says nothing about general equilibrium. In fact `[1/10, 1/5]` contains no
  market-clearing rate of this economy: a numerical solution (not formalized)
  gives aggregate saving around `0.15` against firm capital demand `2.8`–`6.3`
  on the interval, so the equilibrium rate lies below `0`, where `R < 1` and the
  bound here does not apply.
* `β(1+r) ≤ 3/5` is far from `1`, so the bound `A = 40` is loose (the
  stationary distribution sits near `0`); the bound `C*/r` blows up as the
  lower end of the interval tends to `0`.
* As in `Macro/HA/AssetBound`, the result is about the capped problem's
  policy; that it coincides with the uncapped problem's policy is not proved.
-/
module

public import EconLean.Macro.HA.AssetBound

@[expose] public section

namespace Econ

open Set MeasureTheory ProbabilityTheory

namespace AiyagariEconomy

/-- **The asset cap of the risky economy is slack at every interest rate in
`[1/10, 1/5]`, with the same bound `A = 40`.** -/
theorem risky_cap_slack_uniform (r : Icc riskyEconomy.rlo riskyEconomy.rhi)
    {g : riskyEconomy.household.S × Fin 2 → riskyEconomy.household.S}
    (hg : ∀ s, (riskyEconomy.household.slice r).toStochDynProg.policy s = {g s})
    (hgc : Continuous g) :
    (∀ s, (40 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 50) ∧
      ∀ (hgm : Measurable g) (μ : Measure (riskyEconomy.household.S × Fin 2))
        [IsProbabilityMeasure μ], Kernel.Invariant (policyKernel riskyEconomy.Q g hgm) μ →
        μ {s | (40 : ℝ) < s.1} = 0 := by
  have hr1 : (1 / 10 : ℝ) ≤ r := r.2.1
  have hr2 : (r : ℝ) ≤ 1 / 5 := r.2.2
  have hw : riskyEconomy.firm.wage r = 1 / (4 * (r + 1 / 10)) := by
    rw [show riskyEconomy.firm = CDFirm.half from rfl, CDFirm.half_wage _ (by linarith)]
    field_simp; norm_num
  have hu : riskyEconomy.u = Real.sqrt := rfl
  have hβ : riskyEconomy.β = 1 / 2 := rfl
  have hβR : (1 / 2 : ℝ) * (1 + r) ≤ 3 / 5 := by linarith
  have hβR0 : 0 < (1 / 2 : ℝ) * (1 + r) := by positivity
  have hgap : (16 : ℝ) / 25 ≤ 1 - ((1 / 2) * (1 + r)) ^ 2 := by nlinarith
  have hy : riskyEconomy.firm.wage r * 2 ≤ 5 / 2 := by
    rw [hw, show 1 / (4 * ((r : ℝ) + 1 / 10)) * 2 = 1 / (2 * (r + 1 / 10)) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hy0 : 0 ≤ riskyEconomy.firm.wage r * 2 := by rw [hw]; positivity
  have hE0 : ∀ c, 0 < c → EulerGap riskyEconomy.u riskyEconomy.β (1 + r) 0 c := fun c hc => by
    rw [hu, hβ]
    exact sqrt_eulerGap (by norm_num) (by linarith) (by linarith) le_rfl (by nlinarith)
  have hEC : ∀ c, (4 : ℝ) < c → EulerGap riskyEconomy.u riskyEconomy.β (1 + r) (riskyEconomy.firm.wage r * 2) c := fun c hc => by
    rw [hu, hβ]
    exact sqrt_eulerGap (by norm_num) (by linarith) (by linarith) hy0 (by nlinarith)
  have he : ∀ z, riskyEconomy.e z ≤ 2 := fun z => by fin_cases z <;> norm_num [riskyEconomy]
  obtain ⟨h1, h2, h3⟩ := riskyEconomy.household_cap_slack r (by linarith) he (fun _ _ _ => rfl)
    (by rw [hu]; exact sqrt_inada) hE0 hEC (A := 40) (by norm_num)
    (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
    (by nlinarith) (by show (40 : ℝ) < 50; norm_num) hg hgc
  exact ⟨h1, h2, fun hgm μ _ hμ => h3 hgm μ hμ⟩

/-- **At every interest rate in `[1/10, 1/5]` the risky economy has a continuous
optimal policy and a stationary distribution, and the cap is slack with the
common bound `A = 40`.** This is `risky_cap_slack` (stated at `r = 1/10`) for
every admissible `r`. -/
theorem risky_cap_slack_uniform_exists (r : Icc riskyEconomy.rlo riskyEconomy.rhi) :
    ∃ g : riskyEconomy.household.S × Fin 2 → riskyEconomy.household.S, Continuous g ∧
      (∀ s, (riskyEconomy.household.slice r).toStochDynProg.policy s = {g s}) ∧
      (∀ s, (40 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 50) ∧
      ∃ (hg : Measurable g) (μ : Measure (riskyEconomy.household.S × Fin 2)),
        IsProbabilityMeasure μ ∧ Kernel.Invariant (policyKernel riskyEconomy.Q g hg) μ ∧
        ∀ ν : Measure (riskyEconomy.household.S × Fin 2), IsProbabilityMeasure ν →
          Kernel.Invariant (policyKernel riskyEconomy.Q g hg) ν → ν {s | (40 : ℝ) < s.1} = 0 := by
  obtain ⟨g, hgc, hg, hgm, μ, hμp, hμ⟩ := (riskyEconomy.household.slice r).exists_stationary
  obtain ⟨h1, h2, h3⟩ := risky_cap_slack_uniform r hg hgc
  exact ⟨g, hgc, hg, h1, h2, hgm, μ, hμp, hμ, fun ν _ hν => h3 hgm ν hν⟩

end AiyagariEconomy

end Econ
