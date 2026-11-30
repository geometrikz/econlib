# Review: macro batch 32 (capital levy, escape-clause currency crises)

Date: 2026-11-30. Modules: `Macro/Fiscal/CapitalLevy.lean`,
`Macro/Open/EscapeClause.lean`; frozen statements in
`Audit/Statements/MacroBatch32.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the household best response, the Ramsey
tax `τ* = (λ−1)/(2λ−1)`, the ex-post gain `(λ−1)Rk(τ'−τ)`, the best
devaluation, both escape-clause thresholds and the multiplicity interval
(`β² < (α²+β)²`).

Round 1 fixed:
- major: the EscapeClause docstring wrongly claimed Obstfeld's stochastic
  version has the same thresholds; now disclosed as a perfect-foresight
  reduced form, stochastic cutoff version not formalized;
- major: discretion was a simultaneous-move fixed point; now `IsSPE` with a
  policy rule sequentially rational at every `k ≥ 0` and `isSPE_iff`;
- minors: household best response derived (`isHHBR_iff`), not hard-coded;
  `time_inconsistent` gives the unique ex-post optimum; `ramsey_opt` over
  all of ℝ; role of the `τ ≤ 1` bound disclosed; `best_dev_G` on the full
  loss; `unique_peg_z`, `unique_dev_z` in terms of fundamentals.

Round 2 (accept): revaluation wording fixed with `eq_nonneg`; `spe_loss`
ties the welfare loss to the equilibrium; λ = 1 remark marked as not
formalized; docstring lists `ramsey_not_credible`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 42/42 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch32.
- nanoda: 12,416 declarations, no typechecker errors (usual 1 pretty-printer error).
