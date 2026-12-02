/-
# Frozen statements: the strong law of large numbers for finite Markov chains

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch52.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.DP.MarkovStrongLaw

@[expose] public section

namespace Econ.Audit

open Econ.MarkovSLLN Econ.MarkovLLN Finset Filter Topology Matrix MeasureTheory

theorem frozen_slln52_ex_mart_four {Z : Type*} [Fintype Z] {Q : Matrix Z Z ℝ}
    (hQ : IsStochastic Q) {u : Z → ℝ} {K : ℝ} (hK : ∀ z, |u z| ≤ K) (hK0 : 0 ≤ K) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n,
      Ex Q μ n (fun x => mart Q u n x ^ 4) ≤ C * ((n : ℝ) + 1) ^ 2 :=
  ex_mart_four hQ hK hK0

theorem frozen_slln52_tail_four {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ, ∀ δ > 0,
      Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) ≤
        C / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) :=
  tail_four hQ hirr hπ f

theorem frozen_slln52_integral_pre {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}
    (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) (n : ℕ) (g : (Fin (n + 1) → Z) → ℝ) :
    ∫ ω, g (pre n ω) ∂(pathMeasure hQ μ) = Ex Q μ n g :=
  integral_pre hQ hμ n g

theorem frozen_slln52_pathMeasure_cylinder {Z : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}
    (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) (n : ℕ) (x : Fin (n + 1) → Z) :
    (pathMeasure hQ μ).real {ω | ∀ i : Fin (n + 1), ω i = x i} = pathProb Q μ n x :=
  pathMeasure_cylinder hQ hμ n x

theorem frozen_slln52_isProbabilityMeasure_pathMeasure {Z : Type*} [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}
    (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) :
    IsProbabilityMeasure (pathMeasure hQ μ) :=
  isProbabilityMeasure_pathMeasure hQ hμ

theorem frozen_slln52_strong_law {Z : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}
    (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) (hμ : μ ∈ Distributions Z) :
    ∀ᵐ ω ∂(pathMeasure hQ μ), Tendsto (fun n => timeAvg f n (pre n ω)) atTop (𝓝 (π ⬝ᵥ f)) :=
  strong_law hQ hirr hπ f hμ

theorem frozen_slln52_employment_strong_law {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ)
    (hf1 : φ ≤ 1) {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    ∀ᵐ ω ∂(pathMeasure (employment_isStochastic hs.le hs1 hf.le hf1) μ),
      Tendsto (fun n => timeAvg (fun z => if z = 1 then 1 else 0) n (pre n ω)) atTop
        (𝓝 (s / (s + φ))) :=
  employment_strong_law hs hs1 hf hf1 hμ

end Econ.Audit
