# Review: macro batch 30 (Dornbusch overshooting, Balassa–Samuelson)

Date: 2026-11-30. Modules: `Macro/Open/Dornbusch.lean`,
`Macro/Open/BalassaSamuelson.lean`; frozen statements in
`Audit/Statements/MacroBatch30.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the money-market gap `i − i* = x/λ`,
the UIP saddle relation, the goods-market sign conventions, the
characteristic quadratic and its unique positive root (product of roots
`−κδ/λ < 0`), the overshooting formula, the Cobb–Douglas unit cost, the
wage and `p_N` formulas, and the cross-country Balassa–Samuelson relation.

Round 1 fixed:
- major: `overshooting` and `appreciates` were algebra about an arbitrary
  `ν`, not tied to equilibrium. Replaced by `equilibrium_iff`,
  `equilibrium_exists`, level paths `eLevel`/`pLevel`, `overshooting` and
  `appreciates` on the `νstar` saddle path (monotone on `[0, ∞)`, limits).
- minor: disclosed hand-substituted money market/steady state and the
  `t ∈ ℝ` device; `IsEq` now includes `r, w > 0` (rules out spurious
  `rpow` solutions); added `balassa_samuelson_cpi`; Deviations list the law
  of one price, incomplete specialization and the CPI constant; dropped a
  wrong citation.

Round 2 (accept): wording on `σ ≥ 0`, the pre-shock steady state, and the
generality of `overshooting_path`. Not done (nit): `hAT` is redundant given
`IsEq`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 26/26 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch30.
- nanoda: 20,386 declarations, no typechecker errors (usual 1 pretty-printer error).
