# Review record: batch 28 (correlated minmax values)

Module: `EconLean/Games/CorrelatedMinmax.lean` (new); header edit in `Games/MixedMinmax.lean`.
Frozen statements: `EconLean/Audit/Statements/Batch28.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: every statement true and non-vacuous; `sInf` over a compact nonempty set,
attained; own coordinate of μ irrelevant (min over Δ(S) = min over Δ(S₋ᵢ)); two-player equality
correct (including the one-player case). Both recomputed the witness: correlated ½(0,0)+½(1,1)
gives all four actions 0; independent best reply max(p(1−q), (1−p)q, |p+q−1|) > 0, with exact
mixed minmax √5 − 2 at p = q = (3 − √5)/2.

Major (both referees): the header said punishers correlate "through a public randomizing
device"; with a public device the punished player best-responds to each realization (earning 1
in the witness). Fixed: the device is unobserved by the punished player; added a remark that a
public device does not help, and that achievability in the repeated game is not formalized.

Minor/Nit applied: exact value `punishGame_corrMinmax : corrMinmax punishGame 2 = 0` (robust to
`sInf` junk); √5 − 2 noted (by hand, not formalized); witness scope (one three-player game,
2×2×4 after merging payoff-identical actions); stale note in `MixedMinmax` header; "at most one
opponent"; own coordinate remark on the half-half lottery; citation softened to "cf.".

Not applied: `isGreatest_bestCorrDev` (pure = mixed reply by linearity, stated in prose);
formal value √5 − 2.

## Step 2: mechanical checks

- Full `lake build`: 8278 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.CorrelatedMinmax` and `Audit.Statements.Batch28`: OK.
- nanoda on the frozen closure: 15165 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:correlated-minmax` in games.tex.
