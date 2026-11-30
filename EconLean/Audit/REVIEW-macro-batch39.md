# Review: macro batch 39 (indivisible labor, policy ineffectiveness)

Date: 2026-11-30. Modules: `Macro/Labor/Rogerson.lean`,
`Macro/Monetary/PolicyIneffectiveness.lean`; frozen statements in
`Audit/Statements/MacroBatch39.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the lottery aggregation, the planner
optimum `π* = 1/v₀` (and the corner for `v₀ ≤ 1`), the perfectly elastic
labor supply, the decentralization `λ w = B`, and in the Sargent–Wallace
model `E y = 0`, `E p = g E x`, `y = (a (g (x − E x) + e) + u)/(1 + a)`,
`p = g x + (e − u)/(1 + a)`.

Round 1 (revise) fixed:
- major: aggregation was built into the definition; now `EUlot v` is the
  individual lottery with disutility `v`, `rep_agent` derives `log c − B H`,
  `aggregate_depends_only_on_v0` compares different `v`, and
  `divisible_contrast` shows `v H < B H` for strictly convex `v`.
- major: `surprise_matters` was real algebra; replaced by
  `only_surprises_matter` on equilibrium output (`y` depends on `m − E m`).
- minor: log 0 junk value disclosed; `planner_corner`; decentralization;
  `output_eq_general` and `information_advantage` (private signal);
  `price_eq`; `IsEq` docstring weakened; demand block and static
  reduction disclosed.

Round 2 (accept). Minors also done: `only_surprises_matter` without the
public-signal assumption; `exists_eq_general` (existence with a private
signal); `CE_iff` (unique competitive equilibrium equals the planner's
`H = h₀/max(v₀, 1)`). Not done (nits): positivity corollary for the
information-advantage gap; bundling `IsEq` into an `Economy` structure.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 27/27 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch39.
- nanoda: 30,539 declarations, no typechecker errors (usual 1 pretty-printer error).
