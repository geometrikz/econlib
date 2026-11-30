# Audit: econometrics batch 16 (restricted least squares, SSR form of F)

Files: EconLean/Econometrics/RestrictedLS.lean (new). Blueprint: new section appended to chapters/econometrics11.tex.

## Machine checks (Lean 4.36.0)
- `lake build EconLean`: success, no warnings (autoImplicit=false).
- `#print axioms`: 15/15 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker on RestrictedLS: exit 0.
- nanoda (57,347 declarations incl. dependencies): no typechecker errors.
- `leanblueprint pdf`: success, no undefined or duplicate references.

## Adversarial statement review (context-isolated agent)
Full text: independent-econometrics16-statement_review.md. No defects: β̃ formula, SSR_R − SSR_U quadratic form,
SSR form of F and its F(q, n−k) law match Hayashi §1.4 / Greene ch. 5 / Amemiya §1.4; β̃ is proved feasible and
minimising, not just defined.

Responses:
- Concern: `restricted_witness` has q = k, so the restriction set is a point. Added `restricted_slope_witness`
  (intercept + slope, n = 3, testing slope = 0, restriction set a line, F(1,1)).
- Renamed the generic `normal_equations` to `olsCoef_normal_equations`.
- Missing results logged: uniqueness of the restricted minimiser, SSR_U ≤ SSR_R explicitly, Lagrange-multiplier
  form, R² form of F, unbiasedness/variance of β̃.
