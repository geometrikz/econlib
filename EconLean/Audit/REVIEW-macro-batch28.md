# Review: macro batch 28 (deficit finance and the inflation Laffer curve)

Date: 2026-11-30. Modules: `Macro/Monetary/LafferDynamics.lean`,
`Macro/Monetary/SeigniorageSteady.lean`; frozen statements in
`Audit/Statements/MacroBatch28.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the inflation map from the budget
constraint and money demand (timing checked), the steady-state quadratic,
Vieta relations, `1 < πL < πH`, the Laffer-peak meaning of the discriminant
condition, `F′` at the roots, the comparative statics, and the seigniorage
results. `Params` is satisfiable (γ₁ = 4, γ₂ = 1, g = 1/2).

Round 1 fixed:
- major: `IsEq` dropped the date-0 budget constraint with `M₋₁ > 0`, admitting
  `π₀ ∈ [(γ₁ − g)/γ₂, γ₁/γ₂)`. Now requires `m_t > g`; `isEq_iff` bound is
  `(γ₁ − g)/γ₂`; added `πH_lt'`.
- minor: `deriv_F` now about `deriv F` with `0 < F′(πH)`; "locally
  (un)stable" wording; `hg1` explained; `isEq_orbit_of`, `orbit_injective`
  back the continuum claim; doc fixes.

Round 2 (accept): renamed `πL_le_of_isEq`, docstring name/claim fixes,
indeterminacy wording (π₀ free, p₀ then determined by M₋₁), line wrap.
Not done (nit): an explicit `BijOn` statement for the continuum.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 50/50 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch28.
- nanoda: 20,304 declarations, no typechecker errors (usual 1 pretty-printer error).
