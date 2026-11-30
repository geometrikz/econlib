/-
# Frozen statements: Mankiw–Romer–Weil and β/σ-convergence

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch38.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Growth.MankiwRomerWeil
public import EconLean.Macro.Growth.SigmaConvergence

@[expose] public section

namespace Econ.Audit

open Real MeasureTheory ProbabilityTheory Filter Topology

theorem frozen_mrw38_isSS_iff (P : Econ.MankiwRomerWeil.Params) {k h : ℝ} (hk : 0 < k)
    (hh : 0 < h) : P.IsSS k h ↔ log k = P.K ∧ log h = P.H :=
  P.isSS_iff hk hh

theorem frozen_mrw38_existsUnique (P : Econ.MankiwRomerWeil.Params) :
    ∃! kh : ℝ × ℝ, P.IsSS kh.1 kh.2 :=
  P.existsUnique_ss

theorem frozen_mrw38_log_y_ss (P : Econ.MankiwRomerWeil.Params) {k h : ℝ} (hs : P.IsSS k h) :
    log (P.y k h) =
      (P.α * log P.sk + P.β * log P.sh - (P.α + P.β) * log P.m) / (1 - P.α - P.β) :=
  P.log_y_ss hs

theorem frozen_mrw38_saving_effect (P Q : Econ.MankiwRomerWeil.Params) (hα : P.α = Q.α)
    (hβ : P.β = Q.β) (hsh : P.sh = Q.sh) (hm : P.m = Q.m) {k h k' h' : ℝ} (hs : P.IsSS k h)
    (hs' : Q.IsSS k' h') :
    log (Q.y k' h') - log (P.y k h) = P.α / (1 - P.α - P.β) * (log Q.sk - log P.sk) :=
  P.saving_effect Q hα hβ hsh hm hs hs'

theorem frozen_mrw38_ratio_tendsto (P : Econ.MankiwRomerWeil.Params) {k h : ℝ → ℝ}
    (hp : P.IsPath k h) {c : ℝ} (hc : 0 < c) (hk : ∀ t, 0 ≤ t → c ≤ k t) :
    Tendsto (fun t => h t / k t) atTop (𝓝 (P.sh / P.sk)) :=
  P.ratio_tendsto hp hc hk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem frozen_sigma38_var_law {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0) :
    Var[Econ.SigmaConvergence.next c b Y ε; μ] = (1 - b) ^ 2 * Var[Y; μ] + Var[ε; μ] :=
  Econ.SigmaConvergence.var_law hY hε hcov

theorem frozen_sigma38_ols_slope {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0) (hV : 0 < Var[Y; μ]) :
    cov[fun ω => Econ.SigmaConvergence.next c b Y ε ω - Y ω, Y; μ] / Var[Y; μ] = -b :=
  Econ.SigmaConvergence.ols_slope hY hε hcov hV

theorem frozen_sigma38_galton_stationary {c b : ℝ} (hb : 0 < b) (hb1 : b < 1) {Y ε : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0)
    (hstat : Var[Y; μ] = Econ.SigmaConvergence.sigmaStar b (Var[ε; μ]))
    (hV : 0 < Var[Y; μ]) :
    cov[fun ω => Econ.SigmaConvergence.next c b Y ε ω - Y ω, Y; μ] / Var[Y; μ] = -b ∧
      -b < 0 ∧ Var[Econ.SigmaConvergence.next c b Y ε; μ] = Var[Y; μ] :=
  Econ.SigmaConvergence.galton_stationary hb hb1 hY hε hcov hstat hV

theorem frozen_sigma38_tendsto_var {c b s2 : ℝ} (hb : 0 < b) (hb1 : b < 1)
    {Y ε : ℕ → Ω → ℝ} (h : Econ.SigmaConvergence.IsProcess (μ := μ) c b s2 Y ε) :
    Tendsto (fun t => Var[Y t; μ]) atTop (𝓝 (Econ.SigmaConvergence.sigmaStar b s2)) :=
  Econ.SigmaConvergence.tendsto_var hb hb1 h

end Econ.Audit
