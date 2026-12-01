# Review: macro batch 45 (overborrowing policy)

Date: 2026-12-01. Module: `Macro/Open/OverborrowingPolicy.lean`; frozen
statements in `Audit/Statements/MacroBatch45.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee checked the efficiency converse (no crisis ⇒ the
competitive allocation is first best, hence constrained efficient), the
iff with `planner_borrows_less`, the tax formula against the wedge in
`Overborrowing.lean` and Bianchi's Euler form, and both examples
(`c₀ = 8/5, c₁ = 3, c₂ = 24, τ* = 7/8`).

Round 1 (no majors) fixed:
- "decentralized" was only half-proved: added `c1_eq_min` (date-1
  equilibrium unique, `c₁ = min(c₁ᵇ(d), (y₁+y₂−d)/2)`), `c1_strictAnti`,
  `taxed_eq_unique` and `tax_decentralizes` (every taxed equilibrium at `τ*`
  is the planner's allocation); `τ*` described as a constant, not a rule;
- tax/rebate timing stated (`IsCE0Tax`); `τ' = τ*/(1+τ*)` reconciles with the
  "wedge × c₀" form of `Overborrowing.lean`;
- citation of the example corrected; "no crisis (zero shadow value)" wording;
  unformalized complementary fact noted; Dávila–Korinek cited; helpers
  renamed `ob_*`.

Round 2: accept, no remaining nits.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 19/19 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch45.
- nanoda: 27,753 declarations, no typechecker errors (usual 1 pretty-printer error).
