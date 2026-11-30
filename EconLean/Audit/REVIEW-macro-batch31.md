# Review: macro batch 31 (Mundell–Fleming, Krugman–Flood–Garber speculative attacks)

Date: 2026-11-30. Modules: `Macro/Open/MundellFleming.lean`,
`Macro/Open/SpeculativeAttack.lean`; frozen statements in
`Audit/Statements/MacroBatch31.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the floating and fixed IS–LM–BP
solutions, the fiscal/monetary multipliers and signs, the shadow-rate ODE
`u' = u/α`, the bubble family, the jump `s̃(τ) − s̄ = μ(τ − T)`,
`T = (s̄ − d₀)/μ − α`, the reserve loss `αμ` and the money-demand drop.

Round 1 fixed (majors):
- the attack time was defined, not derived: now `sPath`/`rPath` collapse
  paths for any `τ`, `path_clears`, `jump_eq`, `continuousAt_iff`;
- the bubble-free selection was undisclosed: `eq_shadow_add_bubble`,
  `bubble_free`, and disclosure in Deviations;
- the peg "monetary policy ineffective" result was only uniqueness: now
  `peg_credit_offset` (credit expansion fully offset by reserve loss).

Round 2 (no critical/major). Fixed minors: half-line versions
`eq_shadow_add_bubble_after`, `bubble_free_after` (selection on `t > τ`);
`IsEqPath` with `isEqPath_iff` (clearing + no anticipated jump +
nonnegative reserves ⟺ `τ = T`); jump-sign corollaries
`jump_up_of_late`, `jump_down_of_early`. Fixed nits: docstrings on
reserves as residual under the peg, `a, c > 0` as interpretive only, the
`μ` range in `attackTime_anti`. Not done (nit): `0 < b` could be weakened
to `b ≠ 0` in the identities.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 37/37 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch31.
- nanoda: 20,317 declarations, no typechecker errors (usual 1 pretty-printer error).
