/-
# Frozen statements: Rosen–Roback and agglomeration vs congestion

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch20.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Spatial.RosenRoback
public import EconLean.Macro.Spatial.AgglomerationCongestion

@[expose] public section

namespace Econ.Audit

theorem frozen_rr_unique (P : Econ.RosenRoback.Params) {v a p w r : ℝ} (hW : P.WorkerEq v a w r)
    (hF : P.FirmEq p w r) : w = P.wage v a p ∧ r = P.rent v a p :=
  P.unique hW hF

theorem frozen_rr_amenity (P : Econ.RosenRoback.Params) {v a a' p : ℝ} (h : a < a') :
    P.rent v a p < P.rent v a' p ∧ P.wage v a' p < P.wage v a p :=
  P.amenity_raises_rent_lowers_wage h

theorem frozen_rr_productivity (P : Econ.RosenRoback.Params) {v a p p' : ℝ} (h : p < p') :
    P.rent v a p < P.rent v a p' ∧ P.wage v a p < P.wage v a p' :=
  P.productivity_raises_both h

theorem frozen_rr_quality_of_life (P : Econ.RosenRoback.Params) {v a₁ a₂ w₁ w₂ r₁ r₂ : ℝ}
    (h₁ : P.WorkerEq v a₁ w₁ r₁) (h₂ : P.WorkerEq v a₂ w₂ r₂) :
    a₁ - a₂ = P.α * (r₁ - r₂) - (w₁ - w₂) :=
  P.quality_of_life h₁ h₂

theorem frozen_ag_interior_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Econ.Agglomeration.Geography ι) {γ : ℝ} (hγ : γ ≠ 0) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) (hpos : ∀ i, 0 < L i) : L = G.Lstar γ ∧ W = G.Wstar γ :=
  G.interior_unique hγ h hpos

theorem frozen_ag_interior_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Econ.Agglomeration.Geography ι) {γ : ℝ} (hγ : γ ≠ 0) :
    G.IsEq γ (G.Lstar γ) (G.Wstar γ) :=
  G.interior_eq hγ

theorem frozen_ag_congestion_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Econ.Agglomeration.Geography ι) {γ : ℝ} (hγ : 0 < γ) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) : L = G.Lstar γ ∧ W = G.Wstar γ :=
  G.congestion_unique hγ h

theorem frozen_ag_agglomeration_multiple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Econ.Agglomeration.Geography ι) {γ : ℝ} (hγ : γ < 0) {j k : ι} (hjk : j ≠ k) :
    ∃ L L' : ι → ℝ, ∃ W W' : ℝ, G.IsEq γ L W ∧ G.IsEq γ L' W' ∧ L ≠ L' :=
  G.agglomeration_multiple hγ hjk

end Econ.Audit
