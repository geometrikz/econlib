# Review: discrete-time MFG, Lasry–Lions uniqueness (EconLean/Macro/MFG/LasryLions.lean)

Frozen statements: EconLean/Audit/Statements/LasryLions.lean (frozen_ll_*).

## Step 1: context-isolated adversarial review — 2 rounds, final: can be frozen
Round 1 OK: equilibrium notion (symmetric Markov MFE as in Gomes–Mohr–Souza, population-level optimality,
implied by state-by-state optimality); cost accounting; separability; sign and domain (probability vectors)
of the Lasry–Lions condition; duality inequality; uniqueness of the path before T, and at T with strictly
monotone G; flow_isDist, envCost_congr.
Round 1 WRONG: `lasryLions_policy` had a contradictory hypothesis `huniq` (policy rows at t ≥ T and at
zero-mass states never affect cost, so two distinct optimisers always exist when |X| ≥ 2), and its
docstring overclaimed. FIXED: removed; replaced by `lasryLions_common_path` (common path up to T, and
each equilibrium policy is a best response to it), with policy uniqueness described as reducing to
best-response uniqueness on positive-mass states before T.
Round 1 WEAK, FIXED: hF weakened to t < T; docstrings note symmetric Markov equilibria, separability, and
example₁'s non-unique terminal distribution when G = 0.
Round 2: both WRONG findings resolved, no regressions.
Open: existence (Kakutani/Brouwer on the simplex) not formalised, so catalog B5.9 is half covered;
example₁ checks optimality trivially (all policies cost the same against the uniform path); no witness
with strictly monotone G for `lasryLions_common_path`.

## Step 2: mechanical checks — PASS (re-run after the fixes)
- #print axioms on all 6 frozen theorems: propext, Classical.choice, Quot.sound.
- lake env leanchecker on module and frozen file: exit 0.
- nanoda on the exported frozen theorems: 9,451 declarations, no typechecker errors.
