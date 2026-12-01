/-
# Frozen statements: Ricardian equivalence in the intertemporal Keynesian cross

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch47.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.IKCRicardian

@[expose] public section

namespace Econ.Audit

open Econ.IKC Econ.IKCRic Matrix

theorem frozen_ikcric47_isPV_tankM {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ℝ)
    {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) : IsPV q (tankM μ q) :=
  isPV_tankM μ hS

theorem frozen_ikcric47_tank_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ℝ} (hμ : μ ≠ 1)
    {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) (dG dT dY : ι → ℝ) :
    IsEq (tankM μ q) dG dT dY ↔
      q ⬝ᵥ dG = q ⬝ᵥ dT ∧ ∃ k : ℝ, dY = dT + (1 - μ)⁻¹ • (dG - dT) + fun _ => k :=
  tank_iff hμ hS dG dT dY

theorem frozen_ikcric47_ra_iff {ι : Type*} [Fintype ι] {q : ι → ℝ} (hS : ∑ u, q u ≠ 0)
    (dG dT dY : ι → ℝ) :
    IsEq (raM q) dG dT dY ↔ q ⬝ᵥ dG = q ⬝ᵥ dT ∧ ∃ k : ℝ, dY = dG + fun _ => k :=
  ra_iff hS dG dT dY

theorem frozen_ikcric47_ra_ricardian {ι : Type*} [Fintype ι] {q : ι → ℝ} (hS : ∑ u, q u ≠ 0)
    {dG dT dT' dY dY' : ι → ℝ} (e : ι) (hG : dG e = 0) (hT : dT e = 0) (hT' : dT' e = 0)
    (h : IsEq (raM q) dG dT dY) (he : dY e = 0)
    (h' : IsEq (raM q) dG dT' dY') (he' : dY' e = 0) : dY = dY' :=
  ra_ricardian hS e hG hT hT' h he h' he'

theorem frozen_ikcric47_tank_not_ricardian {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ℝ}
    (hμpos : 0 < μ) (hμ1 : μ < 1) {q : ι → ℝ}
    (hS : ∑ u, q u ≠ 0) {dG dT dT' dY dY' : ι → ℝ}
    (e : ι) (hG : dG e = 0) (hT : dT e = 0) (hT' : dT' e = 0)
    (h : IsEq (tankM μ q) dG dT dY) (he : dY e = 0)
    (h' : IsEq (tankM μ q) dG dT' dY') (he' : dY' e = 0) :
    dY - dY' = (-(μ / (1 - μ))) • (dT - dT') ∧ (dT ≠ dT' → dY ≠ dY') :=
  tank_not_ricardian hμpos hμ1 hS e hG hT hT' h he h' he'

theorem frozen_ikcric47_example_deficit :
    (∀ dY : Fin 3 → ℝ,
      (IsEq (tankM (1 / 2) (fun _ : Fin 3 => (1 : ℝ))) 0 ![-1, 1, 0] dY ∧ dY 2 = 0) ↔
        dY = ![1, -1, 0]) ∧
    ∀ dY : Fin 3 → ℝ,
      (IsEq (raM (fun _ : Fin 3 => (1 : ℝ))) 0 ![-1, 1, 0] dY ∧ dY 2 = 0) ↔ dY = 0 :=
  example_deficit

end Econ.Audit
