# Review: macro batch 38 (Mankiw–Romer–Weil, β- vs σ-convergence)

Date: 2026-11-30. Modules: `Macro/Growth/MankiwRomerWeil.lean`,
`Macro/Growth/SigmaConvergence.lean`; frozen statements in
`Audit/Statements/MacroBatch38.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the MRW steady state (log-linear system
with determinant `1 − α − β`), `log y*`, the per-worker equation, the
`α = β = 1/3` coefficients (1, 1, −2), both elasticity comparisons, the
composition-gap ODE, the variance law, the covariance/OLS slope `−b`,
`σ*² = Var ε/(1 − ρ²)`, the σ-convergence criterion and the limit.

Round 1 (revise, all minor) fixed:
- `log_y_ss` no longer called MRW's estimating equation; added
  `log_income_per_worker`; orthogonality assumption named as outside.
- admissibility `s_k + s_h < 1` replaces `s_k, s_h < 1`.
- `gap_decay` docstring no longer claims ratio convergence; added
  `ratio_tendsto` (given `k` bounded below); Deviations list global
  convergence; `IsPath` uses one-sided derivative at 0.
- `elasticity_gt_solow` covers both coefficients.
- σ-module: independence weakened to `cov[Y, ε] = 0`; `ols_slope` with
  `Var Y > 0`; added `galton_stationary` (Quah/Friedman); disclosures on
  `ρ² < 1`, σ vs σ², discrete-time regression, intercept heterogeneity.

Round 2: accept after one docstring fix (done). Nits handled by
docstring: degenerate `isProcess_const` witness, lower bound on `k` in
`ratio_tendsto` is a path assumption. Not done: restating with `ρ² < 1`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 32/32 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch38.
- nanoda: 35,569 declarations, no typechecker errors (usual 1 pretty-printer error).
