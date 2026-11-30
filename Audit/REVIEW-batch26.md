# Review record: batch 26 (adaptive learning in supermodular games, Milgrom–Roberts 1990)

Module: `EconLean/Games/AdaptiveLearning.lean` (new); header edit in `Games/SupermodularISD.lean`.
Frozen statements: `EconLean/Audit/Statements/Batch26.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Referee B: no Major issues. Checked by hand that Cournot play is adaptive (T' = T + 1), that the
empty-window case is not degenerate (it forces T' > T), and gave a 3-action counterexample showing
the complements hypothesis is needed.

Referee A, Major M1: the first draft's `IsAdaptive` (dominance against the set of played profiles)
is the Milgrom–Roberts 1991 GEB form; MR 1990 judge dominance against the order interval spanned by
recent play, which admits more processes, so the draft's Thm. 8 was weaker than the published one.
Fixed: added `orderHull`, `IsAdaptiveHull` (the 1990 notion), `UndominatedAgainst.mono`,
`IsAdaptive.isAdaptiveHull`; all bounds and convergence theorems now assume only `IsAdaptiveHull`.
M2: complements are ordinal (Milgrom–Shannon), weaker than MR's cardinal assumption; now stated.

Minor/Nit findings applied: empty-window docstrings; one T' for all players noted; "finitely many
players" in the liminf remark; self-contained Thm. 8 (`exists_adaptive_between_extremal_nash`);
existence of adaptive processes in every finite game (`greatestCournot_isAdaptive`); witness now
derived from the general theorem; new non-convergence witness (`coordCycle` in `coordGame`:
adaptive, alternates between the two equilibria); simultaneous-move scope and fictitious play
noted; citations corrected (MR 1990, MR 1991, Milgrom–Shannon 1994; Fudenberg–Levine section
reference dropped); `quadCournot` renamed `quadBRDynamics`; stray `omit` removed; stale
"adaptive learning not formalized" in `SupermodularISD` header fixed.

Not applied: generalizing to alternating/inertial updating; renaming `UndominatedAgainst`
(docstring states strict pure dominance).

## Step 2: mechanical checks

- Full `lake build`: 8250 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.AdaptiveLearning` and `Audit.Statements.Batch26`: OK.
- nanoda on the frozen closure: 9471 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:adaptive-learning-supermodular` in games.tex.
