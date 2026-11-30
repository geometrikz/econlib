# Review: macro batch 23 (Shimer puzzle and fundamental surplus; Baumol–Tobin)

Context-isolated adversarial referee, 2026-11-30. Verified: the job-creation condition and Nash wage,
the elasticity definition (y(1−β)/(θ·jc′) = (dθ/dy)(y/θ)), the LS decomposition (η as LS's α),
1 < Υ ≤ 1/η, and all Baumol–Tobin formulas. No wrong formulas, no vacuous hypotheses.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MINOR | `shimer_puzzle` only a crude bound | Added `shimer_calibrated` (r = .012, s = .1, f = 1.355, β = η = .72, b/y = .4 ⇒ 1.7 < ε < 1.75). |
| 2 | MINOR | "about 20" is a std ratio, not an elasticity | Docstring: sd(v/u)/sd(p) ≈ 19; "order of magnitude" dropped. |
| 3 | MINOR | HM calibration only partly modelled | Docstring: "in this model with HM's b/y"; procyclical vacancy costs not modelled. |
| 4 | MINOR | `rigid_elasticity` was a field identity without job creation | Restated with the rigid-wage JC hypothesis; added `rigid_gt` (b < w ⇒ ε_rigid > ε_Nash). |
| 5 | MINOR | Monotonicity of the locus unstated | Added `jc'_pos`, `ylocus_strictMonoOn`; inverse function still not constructed (documented). |
| 6 | MINOR | Unemployment elasticity missing | Added `hasDerivAt_unemp` (θ-elasticity of u is −(1−η)(1−u)). |
| 7 | MINOR | ±1/2 stated only as derivatives | Added `income_elasticity_eq`, `interest_elasticity_eq`. |
| 8 | MINOR | Velocity monotonicity claimed, not proved | Added `velocity_strictMonoOn`. |
| 9 | MINOR | Price homogeneity missing | Added `price_homogeneity`. |
| 10 | COSM. | Homogeneity lemmas on unconstrained reals | Kept (true for all reals by junk values); noted here. |
| 11 | COSM. | Calibration theorems are corollaries | Docstring says so. |
| 12 | COSM. | Pissarides (2009) unused | Citation dropped. |
| 13 | COSM. | Upper bound attained at β = 0 | Added `Υ_zero`. |

Frozen statements: `Audit/Statements/MacroBatch23.lean`. Checks: 49/49 declarations depend only on
[propext, Classical.choice, Quot.sound]; leanchecker OK on all three modules; nanoda: 30,901
declarations, no typechecker errors.
