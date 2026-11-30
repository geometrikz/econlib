# Review: macro batch 36 (welfare cost of business cycles, equity premium puzzle)

Date: 2026-11-30. Modules: `Macro/Consumption/LucasCost.lean`,
`Macro/Consumption/EquityPremiumPuzzle.lean`; frozen statements in
`Audit/Statements/MacroBatch36.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived `E c = c̄`, the closed-form expected
CRRA/log utility via the Gaussian mgf, `λ* = exp(γσ²/2) − 1` and its
uniqueness, the bounds, Lucas's number, `log R_f`, the pricing condition,
the premium `γσb`, and both puzzle inequalities (including the hump shape
of `γ ↦ γg − γ²σ²/2`).

Round 1 fixed:
- major: the 10% risk-free bound depended on a tuned γ window; now stated
  in Weil's form (`log R_f ≤ 1%` forces `β > 1.07`) with the hump shape
  disclosed;
- minors: imperfect-correlation bound relabelled as commentary;
  `lucas_number` stated on the model and two-sided; Lucas (2003) citation
  for `σ = 0.032`; calibration conventions; `λ > −1` remark; tight bound
  `0.06/(0.036·0.167) ≤ γ`.

Round 2 (accept after fix): the risk-free bounds now assume mean log growth
`g ≥ 0.0172` (robust to the arithmetic/log conversion), with
`riskfree_rate_high` weakened to 8% and the Weil form sharpened to
`β > 1.07`; wording harmonised.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 24/24 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch36.
- nanoda: 50,463 declarations, no typechecker errors (usual 1 pretty-printer error).
