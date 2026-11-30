# Review: macro batch 35 (Mankiw menu costs, Caplin–Spulber neutrality)

Date: 2026-11-30. Modules: `Macro/NK/MenuCosts.lean`,
`Macro/NK/CaplinSpulber.lean`; frozen statements in
`Audit/Statements/MacroBatch35.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the optimal relative price and profit
gap, `η(m) = r*(m₀/m − 1) ∈ [0, μ]`, the private gain `η²`, the social
gain `μη + η²/2`, the ratio limit, the `paym` construction, grid invariance
under the `(s, S)` rotation, the average relative price, neutrality and
the sticky/reset dichotomy.

Round 1 fixed (majors):
- MenuCosts' "nominal" shock was a real demand shock (fixed nominal cost):
  rewritten with real demand `1 − p/m` and nominal cost `κ m`, so
  `flex_neutral` holds; shock restricted to admissible contractions;
  `paym` now strict (no tie-break) with an explicit contraction;
- Caplin–Spulber neutrality was only for constant money growth: now for
  every money path rising by `k_t` grid steps per period;
- `sticky_or_reset` was algebra on free variables: now on the model
  (`∃!` resetting firm given `IsGrid`).
Minors: defined `output`/`money`, "(s, S]" wording, private helper.

Round 2 (accept): docstring nits (homogeneity behind `flex_neutral`,
gross vs net social gain, `N ≥ 2`, multiple resets within long periods,
generic citation).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 29/29 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch35.
- nanoda: 14,258 declarations, no typechecker errors (usual 1 pretty-printer error).
