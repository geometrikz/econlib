/-
# Frozen statements: Calvo price dispersion and Diamond's coconut model

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch27.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.NK.PriceDispersion
public import EconLean.Macro.Labor.DiamondCoconut

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_pdisp27_one_le {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 1 < ε) {w p : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i)
    (hN : ∑ i, w i * p i ^ (1 - ε) = 1) : 1 ≤ ∑ i, w i * p i ^ (-ε) :=
  Econ.PriceDispersion.one_le_disp hε hw hsum hp hN

theorem frozen_pdisp27_eq_one_iff {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 1 < ε) {w p : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i)
    (hN : ∑ i, w i * p i ^ (1 - ε) = 1) :
    ∑ i, w i * p i ^ (-ε) = 1 ↔ ∀ j k, w j ≠ 0 → w k ≠ 0 → p j = p k :=
  Econ.PriceDispersion.disp_eq_one_iff hε hw hsum hp hN

theorem frozen_pdisp27_output_lt {ι : Type*} [Fintype ι] {ε A Y N : ℝ} (hε : 1 < ε)
    {w p n : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i)
    (hnorm : ∑ i, w i * p i ^ (1 - ε) = 1) (hY : 0 < Y) (hn : ∀ i, A * n i = p i ^ (-ε) * Y)
    (hN : N = ∑ i, w i * n i) (hdiff : ∃ j k, w j ≠ 0 ∧ w k ≠ 0 ∧ p j ≠ p k) : Y < A * N :=
  Econ.PriceDispersion.output_lt hε hw hsum hp hnorm hY hn hN hdiff

theorem frozen_pdisp27_yun {ι : Type*} [Fintype ι] {ε θ x G : ℝ} (hG : 0 < G) {w p : ι → ℝ}
    (hp : ∀ i, 0 < p i) :
    Econ.PriceDispersion.disp ε (Econ.PriceDispersion.calvoW θ w)
        (Econ.PriceDispersion.calvoP x G p) =
      (1 - θ) * x ^ (-ε) + θ * G ^ ε * Econ.PriceDispersion.disp ε w p :=
  Econ.PriceDispersion.calvo_disp hG hp

theorem frozen_pdisp27_tendsto {ε θ x G : ℝ} (hθ0 : 0 ≤ θ) (hG : 0 < G) (hb : θ * G ^ ε < 1) :
    Tendsto (Econ.PriceDispersion.calvoPath ε θ x G) atTop
      (𝓝 ((1 - θ) * x ^ (-ε) / (1 - θ * G ^ ε))) :=
  Econ.PriceDispersion.tendsto_calvo_path hθ0 hG hb

theorem frozen_pdisp27_one_lt_steady {ε θ x G : ℝ} (hε : 1 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx : 0 < x) (hG : 0 < G) (hG1 : G ≠ 1)
    (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1) (hb : θ * G ^ ε < 1) :
    1 < (1 - θ) * x ^ (-ε) / (1 - θ * G ^ ε) :=
  Econ.PriceDispersion.one_lt_steady hε hθ0 hθ1 hx hG hG1 hreset hb

theorem frozen_coconut27_isSS_iff (P : Econ.Coconut.Params) {e cs : ℝ} :
    P.IsSS e cs ↔ (e = 0 ∧ cs = 0) ∨ (e = P.eH ∧ cs = P.cstar P.eH ∧ P.c ≤ cs) :=
  P.isSS_iff

theorem frozen_coconut27_active_iff (P : Econ.Coconut.Params) :
    (∃ e cs, P.IsSS e cs ∧ 0 < e) ↔ P.r * P.c ≤ P.eH * (P.y - P.c) :=
  P.active_iff

theorem frozen_coconut27_csOf_strictMonoOn (P : Econ.Coconut.Params) :
    StrictMonoOn P.csOf (Set.Ici 0) :=
  P.csOf_strictMonoOn

theorem frozen_coconut27_active_pareto (P : Econ.Coconut.Params)
    (h : P.r * P.c ≤ P.eH * (P.y - P.c)) :
    P.rWu 0 ≤ P.rWu (P.cstar P.eH) ∧ P.rWe 0 0 < P.rWe P.eH (P.cstar P.eH) :=
  P.active_pareto h

end Econ.Audit
