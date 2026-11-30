# Review record: batch 29 (maxmin values)

Module: `EconLean/Games/Maxmin.lean` (new); header edit in `Games/MixedMinmax.lean`.
Frozen statements: `EconLean/Audit/Statements/Batch29.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: definitions standard (inner minimum over pure s₋ᵢ is without loss; own coordinate
overwritten; `sSup` over a compact nonempty set, attained); all statements true and
non-vacuous. Referee B checked a 2×2 game by hand and grid search (maxmin = minmax = 1.5; pure
values 1 and 2).

Major (both referees): the first draft proved only `mᵢ ≤ wᵢ` for n players and equality only for
two players on `Bool`, suggesting `mᵢ < wᵢ` might occur. In fact `mᵢ = wᵢ` for every n (minimax
theorem for `i` against the correlating coalition). Fixed: `maxmin_eq_corrMinmax` (via
`exists_saddle` on the matrix `(t, s) ↦ uᵢ(update s i t)`); the two-player result is now
`maxmin_eq_mixedMinmax_of_twoPlayers` under `AtMostTwoPlayers I` for every player, replacing
the `Bool`-specific section (`boolProfile`, `payoffMatrix`, etc. removed); header rewritten
(mᵢ = wᵢ ≤ vᵢ; equality with two players; strict with three, witness `punishGame`).

Minor/Nit applied: strict-gap witness `exists_maxmin_lt_mixedMinmax`; `maxmin_congr`;
`maxmin_le_of_isMixedNash`; stale `MixedMinmax` header; citation pinpoint softened; "three
players" (not "three or more").

## Step 2: mechanical checks

- Full `lake build`: 8296 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.Maxmin` and `Audit.Statements.Batch29`: OK.
- nanoda on the frozen closure: 16787 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:maxmin` in games.tex.
