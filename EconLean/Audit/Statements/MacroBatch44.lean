/-
# Frozen statements: irreducible finite Markov chains

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch44.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.DP.Irreducible

@[expose] public section

namespace Econ.Audit

open Filter Topology Matrix

theorem frozen_irred44_unique {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {Q : Matrix Z Z ℝ} (hQ : Econ.IsStochastic Q) (hirr : Econ.IsIrreducible Q) :
    ∃ π, Econ.IsInvariant Q π ∧ (∀ π', Econ.IsInvariant Q π' → π' = π) ∧ ∀ z, 0 < π z :=
  hirr.unique_invariant hQ

theorem frozen_irred44_cesaro {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {Q : Matrix Z Z ℝ} (hQ : Econ.IsStochastic Q) (hirr : Econ.IsIrreducible Q) {π : Z → ℝ}
    (hπ : Econ.IsInvariant Q π) {μ : Z → ℝ} (hμ : μ ∈ Econ.Distributions Z) :
    Tendsto (Econ.cesaroAvg Q μ) atTop (𝓝 π) :=
  hirr.tendsto_cesaro hQ hπ hμ

theorem frozen_irred44_flip :
    Econ.IsStochastic Econ.flipChain ∧ Econ.IsIrreducible Econ.flipChain ∧
      (∀ v, ¬Tendsto (fun n => ![(1 : ℝ), 0] ᵥ* (Econ.flipChain ^ n)) atTop (𝓝 v)) ∧
      Tendsto (Econ.cesaroAvg Econ.flipChain ![1, 0]) atTop (𝓝 ![1 / 2, 1 / 2]) :=
  ⟨Econ.flip_isStochastic, Econ.flip_isIrreducible, Econ.flip_not_tendsto.1,
    Econ.flip_not_tendsto.2⟩

theorem frozen_irred44_employment {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f)
    (hf1 : f ≤ 1) :
    Econ.IsInvariant (Econ.employment s f) ![f / (s + f), s / (s + f)] ∧
      (∀ π', Econ.IsInvariant (Econ.employment s f) π' → π' = ![f / (s + f), s / (s + f)]) ∧
      ∀ μ ∈ Econ.Distributions (Fin 2),
        Tendsto (Econ.cesaroAvg (Econ.employment s f) μ) atTop (𝓝 ![f / (s + f), s / (s + f)]) :=
  Econ.employment_stationary hs hs1 hf hf1

theorem frozen_irred44_lake_law {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1)
    {μ : Fin 2 → ℝ} (hμ : μ ∈ Econ.Distributions (Fin 2)) (n : ℕ) :
    (μ ᵥ* (Econ.employment s f ^ n)) 1 - s / (s + f) = (1 - s - f) ^ n * (μ 1 - s / (s + f)) :=
  Econ.employment_unemployment_law hs hs1 hf hf1 hμ n

theorem frozen_irred44_lake_tendsto {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f)
    (hf1 : f ≤ 1) (h2 : s + f < 2) {μ : Fin 2 → ℝ} (hμ : μ ∈ Econ.Distributions (Fin 2)) :
    Tendsto (fun n => μ ᵥ* (Econ.employment s f ^ n)) atTop (𝓝 ![f / (s + f), s / (s + f)]) :=
  Econ.employment_tendsto hs hs1 hf hf1 h2 hμ

end Econ.Audit
