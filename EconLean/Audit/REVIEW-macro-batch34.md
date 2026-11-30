# Review: macro batch 34 (Uzawa's theorem, semi-endogenous growth)

Date: 2026-11-30. Modules: `Macro/Growth/Uzawa.lean`,
`Macro/Growth/SemiEndogenous.lean`; frozen statements in
`Audit/Statements/MacroBatch34.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the equal-growth-rates argument
(three-point exponential rigidity), the Jones–Scrimgeour labor-augmenting
representation, the logistic law `ġ_A = g_A(λn − (1−φ)g_A)` and its limit
`λn/(1−φ)`, and the explicit solution of the idea ODE.

Round 1 fixed:
- critical: `IsPath` required a positive solution on all of ℝ, which is
  impossible for `n = 0` and excludes `g_A(0) > g*` for `n > 0`; now posed
  forward on `[0, ∞)` with `exists_path` for every `A₀ > 0` and a
  non-vacuous `tendsto_gA_zero`;
- major: `uzawa_level` was calculus about free parameters; `uzawa` now
  concludes `∃ A, A 0 = 1 ∧ Ȧ = (g_Y − n) A ∧ representation`;
- minors: BGP on `t ≥ 0` (accumulation on `t > 0`, points 1, 2, 3);
  constant returns only on the positive orthant, `L₀ > 0`; ray-only content
  and non-formalized global version disclosed; `no_scale_effect` names the
  limit; helper naming; non-vacuity witnesses.

Round 2 (accept): from-`T` BGP wording fixed; the `IsBGP` example now has
positive growth; `t > 0` restriction stated in docstrings. Not done (nit):
`uzawa` states `A` with `g_Y` and `K` with `g_K` (equal by
`growth_rates_equal`).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 19/19 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch34.
- nanoda: 28,388 declarations, no typechecker errors (usual 1 pretty-printer error).
