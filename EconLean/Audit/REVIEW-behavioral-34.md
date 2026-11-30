# Review: behavioral round 34 (Rabin's calibration theorem)

File: `EconLean/Behavioral/RabinCalibration.lean` (namespace `Econ.RabinCalibration`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXIV.lean` (11 theorems).
Blueprint: `thm:beh-rabin-calibration`, new section "Calibration of expected utility" in
behavioral.tex (before "Reference-dependent preferences").

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: weak rejection and `Monotone u` are weaker than Rabin's strict forms
(slightly more general); the bound L ≥ 2gℓ/(g − ℓ) + ℓ re-derived by hand; edge cases
(negative G, huge L) fine; 2·110·100/10 + 100 = 2300 checked; CARA witness correct and
the hypotheses are not trivial. MINOR findings, all addressed:
1. Added a non-vacuity witness for the headline example: `cara100_rejects`,
   `cara100_calibrates` (u = −e^{−x/100} rejects lose 100 / gain 110 everywhere).
2. Header states Rabin's strict forms vs the weak forms used here.
3. Header notes the `+ℓ` is slack from whole-step counting (2300 not tight).
4. Bounded-wealth-range version attributed to "Theorem 1 / Table II" and marked
   not formalized.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8178 jobs), no warnings.
- `#print axioms` on 11 library + 11 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: RabinCalibration and BehavioralXXXIV pass.
- leanexport + nanoda: 14417 declarations, no typechecker errors.
