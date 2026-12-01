/-
# Frozen statements: n-dimensional Blanchard–Kahn

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch46.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.DSGE.BlanchardKahnGeneral

@[expose] public section

namespace Econ.Audit

open Econ.BKGeneral Matrix

theorem frozen_bkg46_isSolution_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop)
    (k₀ : {i // pred i} → ℝ) (z : ℕ → ι → ℝ) :
    IsSolution M pred k₀ z ↔ ∃ x, D.L pred x = k₀ ∧ z = D.path x :=
  D.isSolution_iff pred k₀ z

theorem frozen_bkg46_bk_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop) :
    (∀ k₀ : {i // pred i} → ℝ, ∃! z, IsSolution M pred k₀ z) ↔
      Function.Bijective (D.L pred) :=
  D.bk_iff pred

theorem frozen_bkg46_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop) [DecidablePred pred]
    (h : ∀ k₀ : {i // pred i} → ℝ, ∃! z, IsSolution M pred k₀ z) :
    Fintype.card D.Stable = Fintype.card {i // pred i} :=
  D.card_eq_of_unique pred h

theorem frozen_bkg46_no_solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop) [DecidablePred pred]
    (h : Fintype.card D.Stable < Fintype.card {i // pred i}) :
    ∃ k₀ : {i // pred i} → ℝ, ¬∃ z, IsSolution M pred k₀ z :=
  D.no_solution_of_card_lt pred h

theorem frozen_bkg46_indeterminate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop) [DecidablePred pred]
    (h : Fintype.card {i // pred i} < Fintype.card D.Stable)
    {k₀ : {i // pred i} → ℝ} (hex : ∃ z, IsSolution M pred k₀ z) :
    {z | IsSolution M pred k₀ z}.Infinite :=
  D.solutions_infinite_of_card_lt pred h hex

theorem frozen_bkg46_rank_failure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop) [DecidablePred pred]
    (hcard : Fintype.card D.Stable = Fintype.card {i // pred i})
    (hL : ¬Function.Bijective (D.L pred)) :
    (∃ k₀ : {i // pred i} → ℝ, ¬∃ z, IsSolution M pred k₀ z) ∧
      ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsSolution M pred 0 z₁ ∧ IsSolution M pred 0 z₂ :=
  D.rank_failure pred hcard hL

theorem frozen_bkg46_example_coupled :
    (∀ k₀ : {i : Fin 2 // i = 0} → ℝ, ∃! z, IsSolution coupledM (fun i => i = 0) k₀ z) ∧
      ∀ (k₀ : {i : Fin 2 // i = 0} → ℝ) z, IsSolution coupledM (fun i => i = 0) k₀ z →
        ∀ t, z t 1 = -(2 / 3) * z t 0 :=
  example_coupled

theorem frozen_bkg46_example_nonexistence :
    ∃ k₀ : {_i : Fin 2 // True} → ℝ,
      ¬∃ z, IsSolution (diagonal ![(1 / 2 : ℝ), 2]) (fun _ => True) k₀ z :=
  example_nonexistence

theorem frozen_bkg46_example_indeterminacy :
    {z | IsSolution (diagonal ![(1 / 2 : ℝ), 2]) (fun _ => False) (fun _ => 0) z}.Infinite :=
  example_indeterminacy

end Econ.Audit
