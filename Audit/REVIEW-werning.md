# Review: Werning's as-if result, zero liquidity (EconLean/Bridges/Representative/Werning.lean)

Frozen statements: EconLean/Audit/Statements/Werning.lean (frozen_wer_*).

## Step 1: context-isolated adversarial econ review — 2 rounds, final: acceptable to freeze
Round 1 OK: IsZLPrice / isZLPrice_iff (Krusell–Mori–Smith price), timing in v, v_eq, as_if and
as_if_of_acyclical (Werning's acyclical-risk condition), betaHat_ge, betaHat_gt (signs correct: higher q,
lower r), example₁ genuine (κ = 5/9, 5; q = 5·qRA), frozen file faithful.
Round 1 WRONG (docstring): the cyclical claim said "after some transitions"; a numeric counterexample showed
it false. FIXED: the theorem is renamed `more_risk_ge` (monotonicity, "every transition"), and a genuine
covariance statement `countercyclical_ge` was added.
Round 1 WEAK, FIXED: price described as a selection (any q ≥ max supports autarky); "aggregate demand"
sentence softened to an Euler-equation equivalence; scope note on positive mass of states, shares not
normalised, amplification results not formalised; no_risk gloss.
Round 2: WRONG resolved; countercyclical_ge correct and correctly signed (numeric check, 20,000 random
economies, 0 violations). WEAK: the covariance reading needs κ₀(e₀) to be the conditional mean, and the
comparison is state by state. DOCUMENTED in the theorem docstring.
Open: example₁ is extreme (β̂ = 4.75, net rate below −75%); positive-liquidity results not formalised.

## Step 2: mechanical checks — PASS (re-run after the fixes)
- #print axioms on all 9 frozen theorems: propext, Classical.choice, Quot.sound.
- lake env leanchecker on module and frozen file: exit 0.
- nanoda on the exported frozen theorems: 17,900 declarations, no typechecker errors.
