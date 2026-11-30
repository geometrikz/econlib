# Review: macro batch 27 (Calvo price dispersion, Diamond coconut model)

Date: 2026-11-30. Modules: `Macro/NK/PriceDispersion.lean`,
`Macro/Labor/DiamondCoconut.lean`; frozen statements in
`Audit/Statements/MacroBatch27.lean`.

## Step 1: context-isolated adversarial review

Two rounds by a context-isolated referee working from statements and
docstrings only. Re-derived by hand: Calvo normalization and Yun's law,
non-resetters' relative price `p/Π`, the steady state `Δ*` (matches the
textbook closed form once `x` is pinned), the Jensen exponent, Diamond's
Bellman equations, employment flow, `eH`, `cstar`, and the existence
condition `r c ≤ eH (y − c)`. Non-vacuity of `one_lt_steady` checked
(ε = 2, θ = 0.5, Π = 1.1).

Round 1 fixed:
- major: `rWu` dropped the `max` (negative at no trade). Now uses the
  indicator; added `rWe`, `rWu_no_trade`, `rWe_no_trade`.
- major: "Pareto-ranked" was stronger than proved. Added `active_pareto`
  (weak dominance, employed strict) and restated `active_better`.
- minor: tie-break and `b(e) = e` now disclosed; `csOf` (true reservation
  cost for any `e`), `csOf_spec`, `produce_iff`, `csOf_strictMonoOn`;
  `resetPrice` with existence/uniqueness; zero-inflation result now derives
  `x = 1`; `output_lt`; citations trimmed.

Round 2 (no critical/major) fixed: `csOf_unique` and `isSS_cs`,
`produce_mono`, Deviations wording on what limits the number of steady
states, renamed `resetPrice_spec`, softened the CES-aggregate remark, typo.
Not done (nit): `Δ*` written purely as a function of `Π`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 57/57 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch27.
- nanoda: 18,400 declarations, no typechecker errors (usual 1 pretty-printer error).
