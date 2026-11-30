# Review: macro batch 33 (perils of Taylor rules, Krugman liquidity trap)

Date: 2026-11-30. Modules: `Macro/NK/TaylorPerils.lean`,
`Macro/Monetary/KrugmanTrap.lean`; frozen statements in
`Audit/Statements/MacroBatch33.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the two steady states `π*` and `−r`,
the dynamics below the target (gap grows by `φ` until the rule hits zero),
divergence above, local determinacy, the log-utility Euler equation
`(1+i)βPY = M*`, both Krugman branches and the threshold `M*/β`.

Round 1 fixed:
- major: the reduced-form equilibrium (no money demand, TVC or fiscal
  block) was undisclosed; now in Deviations;
- minors: `hits_trap` (finite-time arrival, kinked rule disclosed);
  canonical `local_determinacy` (ε form); Krugman Deviations explain that
  `Y*` cancels and add `trap_const_money`; `trap_expected_mono` on
  equilibrium objects; indeterminacy wording softened; log-linear rates and
  credibility-as-interpretation disclosed; redundant `hM'` dropped.

Round 2 (accept): natural-rate interpretation of `β ≥ 1` added; docstring
re-wrapped. Not done (nits): some `0 < M*` hypotheses are derivable from
`IsEq`; `local_determinacy` could name its radius `r + π*`.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 33/33 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for both modules and MacroBatch33.
- nanoda: 13,009 declarations, no typechecker errors (usual 1 pretty-printer error).
