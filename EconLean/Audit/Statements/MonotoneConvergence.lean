/-
# Frozen statements: convergence to the stationary distribution

Headline statements of `Macro/DP/MonotoneConvergence.lean`,
`Macro/HA/StationaryConvergence.lean` and `slack_mixing` in
`Macro/HA/StationaryUnique.lean`, copied verbatim after the context-isolated
adversarial review (record in `Audit/REVIEW-monotone-convergence.md`). Each
statement is closed by the library theorem, so this file stops compiling if a
library statement is ever weakened.
-/
module

public import EconLean.Macro.HA.StationaryConvergence

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Econ Econ.AiyagariEconomy MeasureTheory ProbabilityTheory

theorem frozen_hpc_upperDist_comp_le_of_splitting {X : Type*} [MeasurableSpace X] [Preorder X] {K : Kernel X X} [IsMarkovKernel K]
    (hK : IsMonotoneKernel K) {c : X} {δ : ℝ} (hδ1 : δ ≤ 1) (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ (K x).real (Iic c)) (hup : ∀ x, δ ≤ (K x).real (Ici c))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ U, IsUpperSet U → MeasurableSet U → |μ.real U - ν.real U| ≤ D)
    {U : Set X} (hU : IsUpperSet U) (hUm : MeasurableSet U) :
    |(K ∘ₘ μ).real U - (K ∘ₘ ν).real U| ≤ (1 - δ) * D := by
  apply Econ.upperDist_comp_le_of_splitting <;> assumption

theorem frozen_hpc_monotone_convergence {X : Type*} [MeasurableSpace X] [Preorder X] {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {U : Set X} (hU : IsUpperSet U)
    (hUm : MeasurableSet U) :
    |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) := by
  apply Econ.monotone_convergence <;> assumption

theorem frozen_hpc_monotone_convergence_integral {X : Type*} [MeasurableSpace X] [Preorder X] {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {f : X → ℝ} (hf : Monotone f)
    (hfm : Measurable f) {m l : ℝ} (hl : 0 ≤ l) (hlo : ∀ x, m ≤ f x)
    (hhi : ∀ x, f x ≤ m + l) :
    |∫ x, f x ∂(iterComp κ μ n) - ∫ x, f x ∂π| ≤ l * (1 - δ) ^ (n / N) := by
  apply Econ.monotone_convergence_integral <;> assumption

theorem frozen_hpc_tendsto_of_monotone_mixing {X : Type*} [MeasurableSpace X] [Preorder X] {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : X} {δ : ℝ} (hδ : 0 < δ)
    (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (∀ U, IsUpperSet U → MeasurableSet U →
      Tendsto (fun n => (iterComp κ μ n).real U) atTop (𝓝 (π.real U))) ∧
    (∀ f : X → ℝ, Monotone f → Measurable f → ∀ m l : ℝ, (∀ x, m ≤ f x) →
      (∀ x, f x ≤ m + l) →
      Tendsto (fun n => ∫ x, f x ∂(iterComp κ μ n)) atTop (𝓝 (∫ x, f x ∂π))) := by
  apply Econ.tendsto_of_monotone_mixing <;> assumption

theorem frozen_hpc_slack_mixing (r : Icc slackEconomy.rlo slackEconomy.rhi)
    (g : slackEconomy.household.S × Fin 2 → slackEconomy.household.S) (hg : Measurable g)
    (hpol : ∀ s, (slackEconomy.household.slice r).toStochDynProg.policy s = {g s}) :
    IsMonotoneKernel (policyKernel slackEconomy.Q g hg) ∧
    ∃ c : slackEconomy.household.S × Fin 2,
      (∀ x, (9 / 10 : ℝ) ^ 321 ≤ ((policyKernel slackEconomy.Q g hg ^ 321) x).real (Iic c)) ∧
      (∀ x, (9 / 10 : ℝ) ^ 321 ≤ ((policyKernel slackEconomy.Q g hg ^ 321) x).real (Ici c)) := by
  apply Econ.AiyagariEconomy.slack_mixing <;> assumption

theorem frozen_hpc_slack_convergence (r : Icc slackEconomy.rlo slackEconomy.rhi)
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
  apply Econ.AiyagariEconomy.slack_convergence <;> assumption

theorem frozen_hpc_slack_equilibrium_stable :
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
  exact Econ.AiyagariEconomy.slack_equilibrium_stable


end Econ.Audit
