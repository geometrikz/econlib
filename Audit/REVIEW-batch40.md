# Review: batch 40, converse of Myerson–Satterthwaite (VCG with participation fees)

File: `EconLean/Mechanism/MyersonSatterthwaiteConverse.lean`; frozen statements
`EconLean/Audit/Statements/Batch40.lean`; blueprint `thm:ms-converse` (mechanism.tex).
Docstring-only update: `Mechanism/MyersonSatterthwaiteSupports.lean` (converse now points here).

## Content
- `vcgFees FB FS`: trade iff c < v, buyer pays c + FB, seller receives v − FS.
- `vcgFees_efficient`, `vcgFees_isBIC`, `vcgFees_isInterimIR` (fees ≤ worst-type VCG rents),
  `vcgFees_budget_eq` (designer surplus = FB + FS − E[(v−c)⁺]), `vcgFees_budget_iff`.
- `exists_efficient_mechanism_iff`: efficient + BIC + interim IR + ex ante weak BB mechanism exists iff
  E[(v−c)⁺] ≤ E[(aB−c)⁺] + E[(v−bS)⁺]; `exists_efficient_mechanism_of_le` (no atomlessness needed);
  `exists_efficient_mechanism_exact` (exact ex ante balance).

## Step 1: two context-isolated adversarial reviews
Verdicts: OK and minor. Hand-checked the payoff algebra; Monte Carlo (four distribution pairs) confirmed
IC, IR at worst types, and the surplus sign. Findings and resolution:
1. Atomlessness bundled into the existence direction: added `exists_efficient_mechanism_of_le`.
2. Non-vacuity of both sides only implicit: docstring now names U[0,1]² (fails; `uniform_satisfies_hypotheses`)
   and U[2,3]×U[0,1] (holds; `postedPrice_ok`).
3. Weak budget balance could leave a surplus: added `exists_efficient_mechanism_exact` (exact ex ante
   balance) and the scope note; ex post exact balance (AGV) disclosed as not formalized.
4. Docstrings: constant fees vs Krishna's max(c, aB)/min(v, bS) payments; worst types are interval
   endpoints; IR converse noted.

## Step 2: mechanical checks
- Full `lake build`: 8230 jobs, 0 warnings, no `sorry`.
- `#print axioms`: propext, Classical.choice, Quot.sound only.
- `leanchecker EconLean.Mechanism.MyersonSatterthwaiteConverse`: OK.
- nanoda over all theorems/lemmas of the file and Batch40: 36916 declarations, no typechecker errors.
- `leanblueprint pdf`: builds. Frozen statements compile.
