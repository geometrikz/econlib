/-
# Frozen statements: overborrowing

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch40.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Open.Overborrowing

@[expose] public section

namespace Econ.Audit

theorem frozen_overb40_eq1_unique (P : Econ.Overborrowing.Params) {d c1 b p : ℝ}
    (hd : P.dbar < d) (h : P.IsEq1 d c1 b p) : c1 = P.c1b d ∧ b = P.bb d :=
  P.eq1_unique_of_crisis hd h

theorem frozen_overb40_amplification (P : Econ.Overborrowing.Params)
    {d d' c1 b p c1' b' p' : ℝ} (h : P.IsEq1 d c1 b p) (hc : c1 < P.y2 - b)
    (h' : P.IsEq1 d' c1' b' p') (hc' : c1' < P.y2 - b') :
    c1' - c1 = -(1 / (1 - P.κ)) * (d' - d) ∧ p' - p = c1' - c1 ∧ 1 < 1 / (1 - P.κ) :=
  P.amplification h hc h' hc'

theorem frozen_overb40_overborrowing (P : Econ.Overborrowing.Params) {dCE c1 b p : ℝ}
    (hCE : P.IsCE0 dCE c1 b p) (hcr : c1 < P.y2 - b) :
    P.Wprime dCE < 0 ∧ P.welfare dCE c1 b = P.W dCE ∧
      ∀ d c1' b' p', dCE < d → 0 < P.y0 + d → P.IsEq1 d c1' b' p' →
        P.welfare d c1' b' < P.welfare dCE c1 b :=
  P.overborrowing hCE hcr

theorem frozen_overb40_planner_borrows_less (P : Econ.Overborrowing.Params)
    {dCE c1 b p dSP c1s bs ps : ℝ} (hCE : P.IsCE0 dCE c1 b p) (hcr : c1 < P.y2 - b)
    (hSP : P.IsPlannerOpt dSP c1s bs ps) : dSP < dCE :=
  P.planner_borrows_less hCE hcr hSP

theorem frozen_overb40_planner_example :
    ∃ (P : Econ.Overborrowing.Params) (dCE c1 b p dSP c1s bs ps : ℝ),
      P.IsCE0 dCE c1 b p ∧ c1 < P.y2 - b ∧ P.IsPlannerOpt dSP c1s bs ps ∧ dSP < dCE :=
  Econ.Overborrowing.Params.planner_example

end Econ.Audit
