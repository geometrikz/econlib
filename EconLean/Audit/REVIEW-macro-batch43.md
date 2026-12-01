# Review: macro batch 43 (Brunnermeier–Sannikov, tractable log-utility form)

Date: 2026-11-30. Module: `Macro/Credit/BrunnermeierSannikov.lean`; frozen
statements in `Audit/Statements/MacroBatch43.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee checked the goods market with log consumption and
`ι = (q − 1)/κ`, the Itô term `σ^q q = q' η σ^η`, `σ^η = (ψ/η − 1)(σ + σ^q)`,
the interior and corner capital-allocation conditions (households' premium
sign), the spiral formula, the crisis `ψ` formula and `η*`, against the
Handbook (2016) §3 log-utility model. No sign errors.

Round 1 fixed:
- major: the crisis branch was never shown satisfiable (only the `ψ ≡ 1`
  corner). Added `crisis_witness`: a state with `ψ < 1`, `ψ > η`, `q' > 0`,
  `σ^q > 0`.
- minor: the corner is described as satisfying the pointwise conditions on
  `[η*, 1)` (the global normal region is typically smaller); the positive
  spiral denominator is attributed to the assumed `σ + σ^q > 0`;
  `crisis_near_zero` is stated as conditional on `q' ≥ 0`; the header says
  results are local implications of the conditions (U may be a point), not
  properties of the solved equilibrium; the equal-ρ restriction is explained
  (q depends on ψ alone; no nondegenerate stationary distribution); Φ(ι) =
  log(κι+1)/κ; AER cited for the idea and the Handbook for the equations; kink
  at `η^ψ` noted.

Round 2: accept (one cosmetic line-length nit, fixed).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 20/20 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch43.
- nanoda: 17,469 declarations, no typechecker errors (usual 1 pretty-printer error).
