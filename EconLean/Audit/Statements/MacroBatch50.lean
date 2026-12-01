/-
# Frozen statements: sequence-space Jacobians and the fake-news algorithm

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch50.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.HA.SequenceSpace

@[expose] public section

namespace Econ.Audit

open Econ.SSJ Finset Filter Topology Matrix

theorem frozen_ssj50_fake_news {Z : Type*} [Fintype Z] [DecidableEq Z] (B : Block Z) (t s : ℕ) :
    B.J (t + 1) (s + 1) = B.J t s + B.fakeNews (t + 1) (s + 1) :=
  B.fake_news t s

theorem frozen_ssj50_J_eq_sum {Z : Type*} [Fintype Z] [DecidableEq Z] (B : Block Z) (t s : ℕ) :
    B.J t s = ∑ k ∈ range (min t s + 1), B.fakeNews (t - k) (s - k) :=
  B.J_eq_sum t s

theorem frozen_ssj50_fakeNews_tendsto_zero_of_pow {Z : Type*} [Fintype Z] [DecidableEq Z]
    (B : Block Z) {π : Z → ℝ}
    (hpow : Tendsto (fun k => B.Λ ^ k) atTop (𝓝 (Matrix.of fun _ z' => π z'))) {s : ℕ}
    (h : ∀ z, ∑ z', B.dΛ s z z' = 0) :
    Tendsto (fun t => B.fakeNews (t + 1) s) atTop (𝓝 0) :=
  B.fakeNews_tendsto_zero_of_pow hpow h

theorem frozen_ssj50_iid_toeplitz {Z : Type*} [Fintype Z] [DecidableEq Z] (B : Block Z)
    {π : Z → ℝ} (hπ : ∑ z, π z = 1) (hΛ : ∀ z z', B.Λ z z' = π z')
    (h : ∀ u z, ∑ z', B.dΛ u z z' = 0) (t s : ℕ) : B.J (t + 2) (s + 2) = B.J (t + 1) (s + 1) :=
  B.iid_toeplitz hπ hΛ h t s

theorem frozen_ssj50_example_nontoeplitz :
    exampleBlock.J 0 0 = 1 ∧ exampleBlock.J 1 1 = 3 / 2 ∧ exampleBlock.J 2 2 = 3 / 2 :=
  example_nontoeplitz

end Econ.Audit
