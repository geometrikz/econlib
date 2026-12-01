/-
# Frozen statements: overborrowing policy

Headline statements copied verbatim after context-isolated adversarial review
(2026-12-01; see `Audit/REVIEW-macro-batch45.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Open.OverborrowingPolicy

@[expose] public section

namespace Econ.Audit

theorem frozen_obpol45_efficient_iff (P : Econ.Overborrowing.Params) {d c1 b p : ℝ}
    (hCE : P.IsCE0 d c1 b p) : P.IsPlannerOpt d c1 b p ↔ ¬c1 < P.y2 - b :=
  P.isPlannerOpt_iff_no_crisis hCE

theorem frozen_obpol45_c1_eq_min (P : Econ.Overborrowing.Params) {d c1 b p : ℝ}
    (h : P.IsEq1 d c1 b p) : c1 = min (P.c1b d) ((P.y1 + P.y2 - d) / 2) :=
  P.c1_eq_min h

theorem frozen_obpol45_tax (P : Econ.Overborrowing.Params) {d c1 b p : ℝ}
    (hSP : P.IsPlannerOpt d c1 b p) (hcr : c1 < P.y2 - b) :
    P.IsCE0Tax (P.tauStar c1 (P.y2 - b)) d c1 b p ∧ 0 < P.tauStar c1 (P.y2 - b) :=
  P.planner_isCE0Tax hSP hcr

theorem frozen_obpol45_tax_unique (P : Econ.Overborrowing.Params) {d c1 b p : ℝ}
    (hSP : P.IsPlannerOpt d c1 b p) (hcr : c1 < P.y2 - b)
    {d' c1' b' p' : ℝ} (h' : P.IsCE0Tax (P.tauStar c1 (P.y2 - b)) d' c1' b' p') :
    d' = d ∧ c1' = c1 ∧ b' = b ∧ p' = p :=
  P.tax_decentralizes hSP hcr h'

theorem frozen_obpol45_slack_example :
    ∃ (P : Econ.Overborrowing.Params) (d c1 b p : ℝ),
      P.IsCE0 d c1 b p ∧ ¬c1 < P.y2 - b ∧ P.IsPlannerOpt d c1 b p :=
  Econ.Overborrowing.Params.slack_example

theorem frozen_obpol45_tax_example :
    ∃ (P : Econ.Overborrowing.Params) (c1 b p : ℝ), P.IsPlannerOpt 0 c1 b p ∧ c1 < P.y2 - b ∧
      P.tauStar c1 (P.y2 - b) = 7 / 8 ∧ P.IsCE0Tax (7 / 8) 0 c1 b p :=
  Econ.Overborrowing.Params.tax_example

end Econ.Audit
