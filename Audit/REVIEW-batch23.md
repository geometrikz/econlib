# Review record: batch 23 (Pearce's lemma, correlated rationalizability)

Files: `EconLean/Games/Pearce.lean` (new), `EconLean/Audit/Statements/Batch23.lean`. Blueprint:
thm:pearce-lemma and thm:corr-rationalizable in games.tex (before the Bayesian games section); the
proof of thm:rationalizable now points to thm:corr-rationalizable for the converse.

## Check 1: two context-isolated adversarial statement reviews (proofs stripped, in parallel)

Both: no Major. Edge cases of `pearce_lemma` checked by hand (D = ∅: both sides true; K = ∅ needs
`hK`); `IsCorrBRSet` standard (lottery over full profiles, support only for j ≠ i, best response over all
of S i); quantifier form of `corrRationalizable_iff_isdMixed` correct; witness A=(3,0), B=(0,3), C=(1,1)
verified. Fixes applied:
- Added `pearceU_mixed_dominated` (½A + ½B strictly beats C), previously only claimed in the docstring.
- Added `corrRationalizable_iff_forall` (rationalizable iff survives every round), the usual form.
- Header: game-level iff not stated separately (only the "best response ⇒ undominated" direction;
  converse used inside the main proof); 3+ player failure under independence now "not formalized";
  citations loosened (no unverified Lemma/Prop numbers for Pearce; Osborne–Rubinstein Lemma 60.1 /
  Prop. 61.2 kept); Bernheim dropped for the correlated notion, Brandenburger–Dekel 1987 cited.
- Matrix-section type variable renamed `C` → `Ω` (clashed with the witness strategy name).
Not done (nits): `corrBR_mem_isdMixed` support condition over all j (harmless, needed for the proof);
a three-player counterexample for independent beliefs.

Build note: the full build caught a name clash with `Cooperative/Core`
(`matrixPayoff_degenerate_left/right`); the Pearce copies were renamed `matrixPayoff_degen_row/col`.

## Check 2: machine checks

- Full `lake build`: 8206 jobs, warning-free.
- `#print axioms` on 12 library theorems and 4 frozen statements: only `propext`, `Classical.choice`,
  `Quot.sound`.
- `leanchecker` on Games.Pearce and Audit.Statements.Batch23: exit 0.
- nanoda: 16,551 declarations, no typechecker errors (usual cosmetic pretty-printer message).
- `leanblueprint pdf`: builds.
