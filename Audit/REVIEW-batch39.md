# Review: batch 39, Myerson–Satterthwaite with separate supports

File: `EconLean/Mechanism/MyersonSatterthwaiteSupports.lean`; frozen statements
`EconLean/Audit/Statements/Batch39.lean`; blueprint `thm:ms-supports` (mechanism.tex).
Docstring-only update: `Mechanism/MyersonSatterthwaite.lean` (Scope now points here).

## Content
- `myerson_satterthwaite_supports` (+ `_expost`): values in [aB,bB], costs in [aS,bS], constraints only
  on these intervals; impossible if E[(aB−c)⁺] + E[(v−bS)⁺] < E[(v−c)⁺] (VCG-rent criterion).
- `myerson_satterthwaite_supports_of_common`: aB ≤ aS, bB ≤ bS ⇒ positive gains suffice.
- `postedPrice_ok` + `gains_pos_of_separated`: with bS ≤ p ≤ aB a posted price works although gains
  are positive, so positive gains alone do not suffice.
- Helpers: `vcg_isICMech_any`, `vcg_rent_eq`, `payment_eq_vcg_gen` (VCG payments up to the worst
  type's rent relative to VCG, for arbitrary other-side support).

## Step 1: two context-isolated adversarial reviews
Verdicts: OK and minor. Both re-derived the payment and budget identities by hand; Monte Carlo confirmed
the U[1,3]/U[0,2] numbers (rents 1/4+1/4, gains 25/24) and the U[2,3]/U[0,1] case. Findings and resolution:
1. "Only on the supports" overstated (hB/hS only require containment): reworded to intervals containing
   the supports.
2. "Condition cannot be dropped" overstated: now "positive gains alone do not suffice", with a formal
   `gains_pos_of_separated`; the converse (Krishna's sufficiency) is disclosed as not formalized.
3. Stale "not formalized" note in MyersonSatterthwaite.lean: updated.
4. Missing ex post budget-balance companion: added `myerson_satterthwaite_supports_expost`.
5. One-way non-overlap wording: now "buyer's support entirely above the seller's".

## Step 2: mechanical checks
- Full `lake build`: 8226 jobs, 0 warnings, no `sorry`.
- `#print axioms`: propext, Classical.choice, Quot.sound only.
- `leanchecker EconLean.Mechanism.MyersonSatterthwaiteSupports`: OK.
- nanoda over all theorems/lemmas of the file and Batch39: 36912 declarations, no typechecker errors.
- `leanblueprint pdf`: builds. Frozen statements compile.
