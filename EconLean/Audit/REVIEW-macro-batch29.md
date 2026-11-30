# Review: macro batch 29 (perpetual youth, prices versus quantities)

Date: 2026-11-30. Modules: `Macro/OLG/PerpetualYouth.lean`,
`Macro/Climate/PricesVsQuantities.lean`; frozen statements in
`Audit/Statements/MacroBatch29.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the consumption rule with annuities, the
incidence of the date-`T` tax (population 1, newborns pay), the aggregate
laws and the aggregate Euler equation, steady-state assets, both expected
welfare formulas, `q̂`, `p̃`, Weitzman's `Δ = σ²(c − b)/(2c²)` and the iffs.
No critical or major findings.

Round 1 (minor/nits) fixed: docstring now says the `AggPath` laws are
assumed, discloses age-independent income, population 1, no transversality
on `H`, and the incidence encoded in `wealthChange`; removed the tautological
`gov_budget`; added `mpc_strictAnti`, `consumption_change`,
`constant_path_assets`; Weitzman benefit-shock remark marked informal and
the role of `b + c > 0` explained.

Round 2 (accept): marked the government-budget remark "not formalized".
Not done (nits): uniform `0 < φ ≤ 1` hypotheses; `σ2` duplicates `hvar`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 28/28 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch29.
- nanoda: 14,901 declarations, no typechecker errors (usual 1 pretty-printer error).
