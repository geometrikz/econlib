# Review: representative agent under complete markets (EconLean/Bridges/Representative/Constantinides.lean)

Frozen statements: EconLean/Audit/Statements/Constantinides.lean (frozen_ctd_*).

## Step 1: context-isolated adversarial econ review — ACCEPT (no WRONG findings)
OK: economy structure (common w, concave differentiable increasing u_i); equilibrium definition
(budget, optimality over the budget set, market clearing); `foc` and its converse `optimal_of_foc`
(budget equality needed and used); Negishi weights λ_i = 1/(marginal utility of wealth), normalisation
consistent under price rescaling; U as sup-convolution over positive splits, junk values of sSup never
reached; `U_aggregate`, `U_supergradient`, `representative_optimal` non-trivial and correctly stated;
common w acknowledged as necessary; example₁ checked with exact fractions (budgets 13/24 and 11/24,
FOC ratios 24/13 and 24/11, clearing at (3, 4)); frozen file matches the library.

WEAK findings and responses:
- `representative_pricing` assumed differentiability that always holds. FIXED: new theorem
  `U_hasDerivAt` (U'(C(s)) = q(s)/w(s)), frozen as frozen_ctd_U_hasDerivAt; docstrings updated.
- Interior equilibria only, not stated. FIXED: documented in `IsEquilibrium`, Scope and blueprint.
- λ independent of the reference event not frozen. FIXED: `lam_indep`, frozen.
- Concavity/monotonicity of U and Cochrane-form SDF corollaries not stated. Open (not claimed).

## Step 2: mechanical checks — PASS (re-run after the fixes)
- #print axioms on all 9 frozen theorems: propext, Classical.choice, Quot.sound.
- lake env leanchecker on module and frozen file: exit 0.
- nanoda on the exported frozen theorems: 27,935 declarations, no typechecker errors.
