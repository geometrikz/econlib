# Review: macro batch 44 (irreducible finite Markov chains)

Date: 2026-11-30. Module: `Macro/DP/Irreducible.lean`; frozen statements in
`Audit/Statements/MacroBatch44.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee checked row-stochastic/row-vector conventions,
irreducibility (Norris's definition), the Cesàro indexing, non-vacuity of all
hypotheses, the flip counterexample's negation, and the steady state
`u = s/(s+f)`.

Round 1 (no majors) fixed:
- the Cesàro result is described as convergence of *expected* occupation
  fractions; the sample-path ergodic theorem (Norris 1.10.2) is noted as not
  formalized;
- the continuum/LLN reading of `μQᵗ` as a cross-section and the timing
  convention are stated;
- added `employment_unemployment_law` (`u_t − u* = (1−s−f)ᵗ (u_0 − u*)`) and
  `employment_tendsto` (no averaging needed when `s + f < 2`);
- citations corrected (Norris §1.7, LPW Prop 1.14 / Cor 1.17 / §1.3,
  Ljungqvist–Sargent lake model); `flip` renamed `flipChain`.

Round 2: accept; docstring nits (rate pointer, LLN pointer, "stationary
cross-section") applied.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 28/28 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch44.
- nanoda: 17,637 declarations, no typechecker errors (usual 1 pretty-printer error).
