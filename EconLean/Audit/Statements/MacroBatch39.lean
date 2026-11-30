/-
# Frozen statements: indivisible labor and policy ineffectiveness

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch39.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Labor.Rogerson
public import EconLean.Macro.Monetary.PolicyIneffectiveness

@[expose] public section

namespace Econ.Audit

open Set MeasureTheory Filter

theorem frozen_rogerson39_rep_agent (P : Econ.Rogerson.Params) (v : ℝ → ℝ) (hv0 : v 0 = 0)
    (hvh : v P.h0 = P.v0) (π c : ℝ) :
    P.EUlot v π c = Real.log c - P.B * (π * P.h0) ∧ P.EUlot v π c = P.EU π c :=
  P.rep_agent v hv0 hvh π c

theorem frozen_rogerson39_labor_supply (P : Econ.Rogerson.Params) (lam w : ℝ) :
    (lam * w = P.B → {H | P.LaborOpt lam w H} = Icc 0 P.h0) ∧
    (P.B < lam * w → {H | P.LaborOpt lam w H} = {P.h0}) ∧
    (lam * w < P.B → {H | P.LaborOpt lam w H} = {0}) :=
  P.labor_supply lam w

theorem frozen_rogerson39_planner_opt (P : Econ.Rogerson.Params) {A : ℝ} (hA : 0 < A)
    (hv1 : 1 ≤ P.v0) :
    1 / P.v0 ∈ Ioc 0 1 ∧ ∀ π ∈ Ioc (0 : ℝ) 1, π ≠ 1 / P.v0 → P.W A π < P.W A (1 / P.v0) :=
  P.planner_opt hA hv1

theorem frozen_rogerson39_CE_iff (P : Econ.Rogerson.Params) {A : ℝ} (hA : 0 < A) (H : ℝ) :
    P.IsCE A H ↔ H = P.h0 / max P.v0 1 :=
  P.CE_iff hA H

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {F : MeasurableSpace Ω}

theorem frozen_swallace39_output_eq (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ}
    (ha : 0 < a) {x e u p y : Ω → ℝ} (hx : StronglyMeasurable[F] x) (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : Econ.PolicyIneffectiveness.IsEq μ F a g x e u p y) :
    y =ᵐ[μ] fun ω => (a * e ω + u ω) / (1 + a) :=
  Econ.PolicyIneffectiveness.output_eq hF ha hx hxi he he0 hu hu0 h

theorem frozen_swallace39_only_surprises (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ}
    (ha : 0 < a) {x e u p y : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : Econ.PolicyIneffectiveness.IsEq μ F a g x e u p y) :
    y =ᵐ[μ] (a / (1 + a)) • (g • x + e - μ[g • x + e | F]) + (1 / (1 + a)) • u ∧
      0 < a / (1 + a) ∧ a / (1 + a) < 1 :=
  Econ.PolicyIneffectiveness.only_surprises_matter hF ha hxi he he0 hu hu0 h

theorem frozen_swallace39_information_advantage (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)]
    {a g g' : ℝ} (ha : 0 < a) {x e u p y p' y' : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : Econ.PolicyIneffectiveness.IsEq μ F a g x e u p y)
    (h' : Econ.PolicyIneffectiveness.IsEq μ F a g' x e u p' y') :
    y - y' =ᵐ[μ] fun ω => a * (g - g') * (x ω - μ[x | F] ω) / (1 + a) :=
  Econ.PolicyIneffectiveness.information_advantage hF ha hxi he he0 hu hu0 h h'

theorem frozen_swallace39_exists_eq (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ}
    (ha : 0 < a) {x e u : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) :
    ∃ p y, Econ.PolicyIneffectiveness.IsEq μ F a g x e u p y :=
  Econ.PolicyIneffectiveness.exists_eq_general hF ha hxi he he0 hu hu0

end Econ.Audit
