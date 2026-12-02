/-
# Frozen statements: asymptotic variance of Markov time averages

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch51.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.DP.MarkovVariance

@[expose] public section

namespace Econ.Audit

open Econ.MarkovVar Econ.MarkovLLN Finset Filter Topology Matrix

theorem frozen_mvar51_ex_mart_sq_eq {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    {μ : Z → ℝ} (hQ : IsStochastic Q) (u : Z → ℝ) (n : ℕ) :
    Ex Q μ n (fun x => mart Q u n x ^ 2) = ∑ k ∈ range n, (μ ᵥ* (Q ^ k)) ⬝ᵥ condVar Q u :=
  ex_mart_sq_eq hQ u n

theorem frozen_mvar51_asymVar_tendsto {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    {μ : Z → ℝ} (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (hμ : μ ∈ Distributions Z) (f : Z → ℝ) {u : Z → ℝ}
    (hu : u - Q *ᵥ u = f - fun _ => π ⬝ᵥ f) :
    Tendsto (fun n : ℕ =>
        Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * (π ⬝ᵥ f)) ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 (asymVar Q π u)) :=
  asymVar_tendsto hQ hirr hπ hμ f hu

theorem frozen_mvar51_asymVar_eq {Z : Type*} [Fintype Z] {Q : Matrix Z Z ℝ} {π : Z → ℝ}
    (hπ : IsInvariant Q π) (u : Z → ℝ) :
    asymVar Q π u = π ⬝ᵥ ((fun w => u w ^ 2) - (Q *ᵥ u) * (Q *ᵥ u)) :=
  asymVar_eq hπ u

theorem frozen_mvar51_asymVar_nonneg {Z : Type*} [Fintype Z] {Q : Matrix Z Z ℝ}
    (hQ : IsStochastic Q) {π : Z → ℝ} (hπ : IsInvariant Q π) (u : Z → ℝ) :
    0 ≤ asymVar Q π u :=
  asymVar_nonneg hQ hπ u

theorem frozen_mvar51_asymVar_indep {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) {u v : Z → ℝ}
    (hu : u - Q *ᵥ u = f - fun _ => π ⬝ᵥ f) (hv : v - Q *ᵥ v = f - fun _ => π ⬝ᵥ f) :
    asymVar Q π u = asymVar Q π v :=
  asymVar_indep hQ hirr hπ f hu hv

theorem frozen_mvar51_iid_asymVar {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    {μ : Z → ℝ} {π : Z → ℝ} (hπpos : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1)
    (hQ : ∀ z z', Q z z' = π z') (hμ : μ ∈ Distributions Z) (f : Z → ℝ) :
    Tendsto (fun n : ℕ =>
        Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * (π ⬝ᵥ f)) ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 (π ⬝ᵥ (fun z => f z ^ 2) - (π ⬝ᵥ f) ^ 2)) :=
  iid_asymVar hπpos hπ1 hQ hμ f

theorem frozen_mvar51_employment_asymVar {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ)
    (hf1 : φ ≤ 1) {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    Tendsto (fun n : ℕ =>
        Ex (employment s φ) μ n (fun x =>
          (pathSum (fun z => if z = 1 then 1 else 0) n x - ((n : ℝ) + 1) * (s / (s + φ))) ^ 2) /
          ((n : ℝ) + 1))
      atTop (𝓝 (s / (s + φ) * (1 - s / (s + φ)) * (1 + (1 - s - φ)) / (1 - (1 - s - φ)))) :=
  employment_asymVar hs hs1 hf hf1 hμ

theorem frozen_mvar51_flip_asymVar {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    Tendsto (fun n : ℕ =>
        Ex flipChain μ n (fun x =>
          (pathSum (fun z => if z = 0 then 1 else 0) n x - ((n : ℝ) + 1) * (1 / 2)) ^ 2) /
          ((n : ℝ) + 1))
      atTop (𝓝 0) :=
  flip_asymVar hμ

end Econ.Audit
