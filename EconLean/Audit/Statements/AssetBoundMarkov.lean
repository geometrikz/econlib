/-
# Frozen statements: the endogenous asset bound with Markov income

Headline statements of `Macro/HA/AssetBoundMarkov.lean`, copied verbatim after
the context-isolated adversarial review (record in
`Audit/REVIEW-asset-bound-markov.md`). Each statement is closed by the library
theorem. The definition pins guarantee only that the frozen statements unfold
to the same terms as the library's; `EulerGap`, `StochSavings` and
`AiyagariEconomy` are pinned in `Audit/Statements/AssetBound` and earlier files.
-/
module

public import EconLean.Macro.HA.AssetBoundMarkov

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Econ MeasureTheory ProbabilityTheory

/-- Pins the persistent-income household. -/
theorem frozen_abm_defs (z z' : Fin 2) (a : ℝ) :
    StochSavings.persistentHousehold.u = Real.sqrt ∧
    StochSavings.persistentHousehold.h a z = 11 / 10 * a + ![0, 1] z ∧
    StochSavings.persistentHousehold.Q z z' = (if z = z' then 9 / 10 else 1 / 10) ∧
    StochSavings.persistentHousehold.β = 1 / 2 ∧ StochSavings.persistentHousehold.kbar = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section Household

variable {Z : Type*} [Fintype Z] [TopologicalSpace Z] [DiscreteTopology Z] {M : StochSavings Z}
  {g : M.S × Z → M.S}

theorem frozen_abm_policy_lt_self_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A)
    (s : M.S × Z) (hs : A ≤ s.1) : (g s : ℝ) < s.1 :=
  StochSavings.policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s hs

theorem frozen_abm_policy_le_max_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A) (s : M.S × Z) :
    (g s : ℝ) ≤ max A s.1 :=
  StochSavings.policy_le_max_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s

theorem frozen_abm_policy_lt_kbar_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A) (hAk : A < M.kbar)
    (s : M.S × Z) : (g s : ℝ) < M.kbar :=
  StochSavings.policy_lt_kbar_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC hAk s

theorem frozen_abm_measure_gt_eq_zero_markov [MeasurableSpace Z] [BorelSpace Z]
    (hg : ∀ s, M.toStochDynProg.policy s = {g s}) (hgc : Continuous g)
    {R ybar Cstar A : ℝ} {inc : Z → ℝ} (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A)
    (hgm : Measurable g) (μ : Measure (M.S × Z)) [IsProbabilityMeasure μ]
    (hμ : Kernel.Invariant (policyKernel M.Q g hgm) μ) : μ {s | A < (s.1 : ℝ)} = 0 :=
  StochSavings.measure_gt_eq_zero_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC hgm μ hμ

end Household

theorem frozen_abm_persistentHousehold_not_iid :
    StochSavings.persistentHousehold.Q 0 0 ≠ StochSavings.persistentHousehold.Q 1 0 :=
  StochSavings.persistentHousehold_not_iid

theorem frozen_abm_persistentHousehold_assetBound :
    ∃ g : StochSavings.persistentHousehold.S × Fin 2 → StochSavings.persistentHousehold.S,
      Continuous g ∧ (∀ s, StochSavings.persistentHousehold.toStochDynProg.policy s = {g s}) ∧
      (∀ s, (15 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 20) ∧
      ∃ (hg : Measurable g) (μ : Measure (StochSavings.persistentHousehold.S × Fin 2)),
        IsProbabilityMeasure μ ∧
          Kernel.Invariant (policyKernel StochSavings.persistentHousehold.Q g hg) μ ∧
        ∀ ν : Measure (StochSavings.persistentHousehold.S × Fin 2), IsProbabilityMeasure ν →
          Kernel.Invariant (policyKernel StochSavings.persistentHousehold.Q g hg) ν →
            ν {s | (15 : ℝ) < s.1} = 0 :=
  StochSavings.persistentHousehold_assetBound

section Aiyagari

variable {Z : Type*} [Fintype Z] [TopologicalSpace Z] [DiscreteTopology Z]

theorem frozen_abm_household_cap_slack_markov (E : AiyagariEconomy Z) (r : Icc E.rlo E.rhi) (hr : 0 < (r : ℝ)) {emax Cstar A : ℝ}
    (he : ∀ z, E.e z ≤ emax)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < E.u d - E.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap E.u E.β (1 + r) 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap E.u E.β (1 + r) (E.firm.wage r * emax) c)
    (hA0 : 0 < A) (hAC : Cstar ≤ r * A)
    (hAk : A < E.kbar) {g : E.household.S × Z → E.household.S}
    (hg : ∀ s, (E.household.slice r).toStochDynProg.policy s = {g s}) (hgc : Continuous g) :
    (∀ s, A ≤ (s.1 : ℝ) → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < E.kbar) ∧
      ∀ [MeasurableSpace Z] [BorelSpace Z] (hgm : Measurable g) (μ : Measure (E.household.S × Z))
        [IsProbabilityMeasure μ], Kernel.Invariant (policyKernel E.Q g hgm) μ →
        μ {s | A < (s.1 : ℝ)} = 0 :=
  AiyagariEconomy.household_cap_slack_markov E r hr he hI hE0 hEC hA0 hAC hAk hg hgc

end Aiyagari

end Econ.Audit
