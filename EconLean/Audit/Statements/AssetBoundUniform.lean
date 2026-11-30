/-
# Frozen statements: uniform asset bound across interest rates

Headline statements of `Macro/HA/AssetBoundUniform.lean`, copied verbatim after
the context-isolated adversarial review (record in
`Audit/REVIEW-asset-bound-uniform.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Macro.HA.AssetBoundUniform

@[expose] public section

namespace Econ.Audit

open Set Econ MeasureTheory ProbabilityTheory

theorem frozen_abu_risky_cap_slack_uniform
    (r : Icc AiyagariEconomy.riskyEconomy.rlo AiyagariEconomy.riskyEconomy.rhi)
    {g : AiyagariEconomy.riskyEconomy.household.S × Fin 2 →
      AiyagariEconomy.riskyEconomy.household.S}
    (hg : ∀ s, (AiyagariEconomy.riskyEconomy.household.slice r).toStochDynProg.policy s = {g s})
    (hgc : Continuous g) :
    (∀ s, (40 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 50) ∧
      ∀ (hgm : Measurable g) (μ : Measure (AiyagariEconomy.riskyEconomy.household.S × Fin 2))
        [IsProbabilityMeasure μ],
        Kernel.Invariant (policyKernel AiyagariEconomy.riskyEconomy.Q g hgm) μ →
        μ {s | (40 : ℝ) < s.1} = 0 :=
  AiyagariEconomy.risky_cap_slack_uniform r hg hgc

theorem frozen_abu_risky_cap_slack_uniform_exists
    (r : Icc AiyagariEconomy.riskyEconomy.rlo AiyagariEconomy.riskyEconomy.rhi) :
    ∃ g : AiyagariEconomy.riskyEconomy.household.S × Fin 2 →
        AiyagariEconomy.riskyEconomy.household.S, Continuous g ∧
      (∀ s, (AiyagariEconomy.riskyEconomy.household.slice r).toStochDynProg.policy s = {g s}) ∧
      (∀ s, (40 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 50) ∧
      ∃ (hg : Measurable g) (μ : Measure (AiyagariEconomy.riskyEconomy.household.S × Fin 2)),
        IsProbabilityMeasure μ ∧
        Kernel.Invariant (policyKernel AiyagariEconomy.riskyEconomy.Q g hg) μ ∧
        ∀ ν : Measure (AiyagariEconomy.riskyEconomy.household.S × Fin 2), IsProbabilityMeasure ν →
          Kernel.Invariant (policyKernel AiyagariEconomy.riskyEconomy.Q g hg) ν →
          ν {s | (40 : ℝ) < s.1} = 0 :=
  AiyagariEconomy.risky_cap_slack_uniform_exists r

end Econ.Audit
