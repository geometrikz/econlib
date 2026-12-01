/-
# Frozen statements: the law of large numbers for finite Markov chains

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch49.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.DP.MarkovLLN

@[expose] public section

namespace Econ.Audit

open Econ Econ.MarkovLLN Matrix Filter Topology

theorem frozen_mlln49_ex_last_marginal {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Q : Matrix Z Z ℝ} {μ : Z → ℝ} (f : Z → ℝ) (n : ℕ) :
    Ex Q μ n (fun x => f (x (Fin.last n))) = (μ ᵥ* (Q ^ n)) ⬝ᵥ f :=
  ex_last_marginal f n

theorem frozen_mlln49_poisson_exists {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) {g : Z → ℝ} (hg : π ⬝ᵥ g = 0) : ∃ u, u - Q *ᵥ u = g :=
  poisson_exists hQ hirr hπ hg

theorem frozen_mlln49_lln_L2 {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ,
      Ex Q μ n (fun x => (timeAvg f n x - π ⬝ᵥ f) ^ 2) ≤ C / ((n : ℝ) + 1) :=
  lln_L2 hQ hirr hπ f

theorem frozen_mlln49_lln_prob_uniform {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ, ∀ δ > 0,
      Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) ≤
        C / (δ ^ 2 * ((n : ℝ) + 1)) :=
  lln_prob_uniform hQ hirr hπ f

theorem frozen_mlln49_lln_prob {Z : Type*} [Fintype Z] [DecidableEq Z]
    {Q : Matrix Z Z ℝ} {μ : Z → ℝ} (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) (hμ : μ ∈ Distributions Z) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0))
      atTop (𝓝 0) :=
  lln_prob hQ hirr hπ f hμ hδ

theorem frozen_mlln49_employment_lln {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ)
    (hf1 : φ ≤ 1) {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Ex (employment s φ) μ n
      (fun x => if δ ≤ |timeAvg (fun z => if z = 1 then 1 else 0) n x - s / (s + φ)| then 1 else 0))
      atTop (𝓝 0) :=
  employment_lln hs hs1 hf hf1 hμ hδ

end Econ.Audit
