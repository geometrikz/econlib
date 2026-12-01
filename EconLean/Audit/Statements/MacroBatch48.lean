/-
# Frozen statements: multi-period tax smoothing on an event tree

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch48.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Fiscal.AMSSTree

@[expose] public section

namespace Econ.Audit

open Econ.AMSSTree

theorem frozen_amsst48_isOptimal_euler {S : Type*} [Fintype S] (E : Env S) {C C' : ℝ → ℝ}
    (hC : ∀ x, HasDerivAt C (C' x) x) {b : List S → ℝ}
    (hopt : E.IsOptimal C b) : E.Euler C' b :=
  E.isOptimal_euler hC hopt

theorem frozen_amsst48_isOptimal_iff {S : Type*} [Fintype S] (E : Env S) {C C' : ℝ → ℝ}
    (hC : ∀ x, HasDerivAt C (C' x) x)
    (hconv : ∀ x y, C x + C' x * (y - x) ≤ C y) (b : List S → ℝ) :
    E.IsOptimal C b ↔ E.Euler C' b :=
  E.isOptimal_iff hC hconv b

theorem frozen_amsst48_martingale_quad {S : Type*} [Fintype S] (E : Env S) {κ : ℝ}
    (hκ : 0 < κ) (hβR : E.β * E.R = 1) {b : List S → ℝ}
    (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (h : List S) (hlen : h.length < E.T) :
    E.tax b h = ∑ s, E.π s * E.tax b (s :: h) :=
  E.martingale_quad hκ hβR hopt h hlen

theorem frozen_amsst48_expected_tax_of_optimal {S : Type*} [Fintype S] (E : Env S) {κ : ℝ}
    (hκ : 0 < κ) (hβR : E.β * E.R = 1)
    {b : List S → ℝ} (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (t : ℕ) (ht : t ≤ E.T) :
    ∑ v : Fin t → S, E.prob (List.ofFn v) * E.tax b (List.ofFn v) = E.tax b [] :=
  E.expected_tax_of_optimal hκ hβR hopt t ht

theorem frozen_amsst48_deterministic_constant {S : Type*} [Fintype S] [Unique S] (E : Env S)
    {κ : ℝ} (hκ : 0 < κ) (hβR : E.β * E.R = 1)
    {b : List S → ℝ} (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (t : ℕ) (ht : t ≤ E.T) :
    E.tax b (List.replicate t default) = E.tax b [] :=
  E.deterministic_constant hκ hβR hopt t ht

theorem frozen_amsst48_example_smoothing :
    smoothEnv.IsOptimal (fun x => x ^ 2) smoothDebt ∧
      ∀ h : List Unit, h.length ≤ 2 → smoothEnv.tax smoothDebt h = 1 / 3 :=
  example_smoothing

theorem frozen_amsst48_example_stochastic :
    shockEnv.IsOptimal (fun x => x ^ 2) shockDebt ∧
      shockEnv.tax shockDebt [] = 1 / 2 ∧ shockEnv.tax shockDebt [true] = 3 / 2 ∧
      shockEnv.tax shockDebt [false] = -(1 / 2) :=
  example_stochastic

end Econ.Audit
