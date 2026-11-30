# Review record: batch 22 (rationalizability and mixed dominance in supermodular games)

Files: `EconLean/Games/SupermodularRationalizable.lean` (new), `EconLean/Audit/Statements/Batch22.lean`;
header-only edit to `Games/SupermodularISD.lean` (points to the new file). Blueprint:
thm:supermodular-rationalizable in games.tex (after thm:supermodular-isd).

## Check 1: two context-isolated adversarial statement reviews (proofs stripped, in parallel)

Both: no Major; every theorem true, non-vacuous, IsLeast/IsGreatest directions right; quadGame witness
verified by hand (mixed deletion leaves {1,2} then {2}). Fixes applied:
- Header framing of correlated beliefs corrected: correlated rationalizability is weakly larger than
  independent, equals the `isdMixed` limit in finite games (Pearce 1984, not formalized), and so its
  extremal elements are also the extremal equilibria.
- Citations: mixed-dominance version cited as "MR 1990 Thm. 5 and the discussion following it";
  rationalizability version as "a corollary of Thm. 5, noted there".
- SupermodularISD header no longer says the mixed and rationalizability versions are unformalized.
- Docstring now notes the `isdMixed` conclusion holds at every later round.
Not done (nits): a witness with several equilibria / with `isdMixed n ⊊ isd n`; moving
`strictlyDominatedMixed_of_pure` to Rationalizability.lean (other owner's file).

## Check 2: machine checks

- Full `lake build`: 8178 jobs, warning-free.
- `#print axioms` on 11 library theorems and 3 frozen statements: only `propext`, `Classical.choice`,
  `Quot.sound`.
- `leanchecker` on SupermodularRationalizable, SupermodularISD, Audit.Statements.Batch22: exit 0.
- nanoda: 13,954 declarations, no typechecker errors (usual cosmetic pretty-printer message).
- `leanblueprint pdf`: builds.
