# Review: macro batch 37 (Malthusian trap, Kremer hyperbolic growth)

Date: 2026-11-30. Modules: `Macro/Growth/Malthus.lean`,
`Macro/Growth/Kremer.lean`; frozen statements in
`Audit/Statements/MacroBatch37.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the log-linear income law and
`x* = log ȳ + g/(αθ)`, the Malthusian population `L = R (A/ȳ)^{1/α}`, the
ODE `L̇ = (g/α) L²`, the hyperbolic solution, the explosion date
`T* = α/(g L₀)`, the explicit path, and the separated-regions comparison.

Round 1 (revise) fixed:
- major: `better_technology` was a ring identity on numbers; now stated on
  the two equilibrium paths with `a₀ < a₀'` (incomes → ȳ, log-population gap
  → `(a₀' − a₀)/α`, eventually more populous).
- major: Kremer `growth_rate` was `x²/x = x`; now `HasDerivAt (log L)` with
  derivative `(g/α) L`; added `tech_growth` (`d log A/dt = g L`).
- major: `larger_population_faster` compared levels and regions differing in
  technology; replaced by `larger_region` with explicit land `R`, equal
  initial technology, `R < R'`: larger population, faster technological
  progress (as derivatives), strictly higher technology for `t > 0`.
- minor: added Ashraf–Galor `pop_growth_rate` (→ `g/α`), `xstar_gt`,
  `path_unique`, explosion for every path; α described as land share;
  Kremer notation (`α = 1 − α_K`), knife-edge, `T ≤ 0` vacuity disclosed.

Round 2: accept. Nits not done: level-ratio corollary (docstring reworded
to the proved log gap instead), path-limit version of
`growth_raises_income`, exported density comparison, unused `hα1`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 35/35 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch37.
- nanoda: 28,452 declarations, no typechecker errors (usual 1 pretty-printer error).
