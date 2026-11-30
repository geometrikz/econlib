# Review record: batch 24 (rationalizability in two-player games)

Module: `EconLean/Games/RationalizableTwoPlayer.lean` (new); header edit in `Games/Pearce.lean`.
Frozen statements: `EconLean/Audit/Statements/Batch24.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: no Major issues; every statement true, non-vacuous, quantifiers correct
(`∃ N ∀ n ≥ N ∀ i t`, `[Nonempty (S i)]` inherited and standard).

Findings applied:
- Name `TwoPlayers` read as "exactly two": renamed to `AtMostTwoPlayers` (`atMostTwoPlayers_bool`);
  docstrings now say "at most two players" (one player / no players are harmless edge cases).
- MWG attribution: MWG's equivalence is for mixed strategies; docstrings now say "pure-strategy
  version" and cite MWG §8.C without a proposition number.
- Dominator support: header now notes that `StrictlyDominatedMixed` restricts dominators to
  surviving strategies, which gives the same surviving sets in finite games.
- Stale "not formalized" note in `Games/Pearce.lean` header: now points to this module.
- Witness: added `pearceGame` (two-player embedding of `pearceU`): `C` is not rationalizable
  (deleted in round 1 by ½A+½B, proved through the main theorem), `A` is (pure Nash equilibrium).
- `sum_eq_of_twoPlayers` docstring clarified ("any function g").

Not applied (other thread's file): `Games/Rationalizability.lean` header still says the two-player
converse is not formalized; it should point to `Games/RationalizableTwoPlayer`. Flagged to the
integrator.

## Step 2: mechanical checks

- Full `lake build`: 8220 jobs, success, 0 warnings.
- `#print axioms` on all frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.RationalizableTwoPlayer`, `Games.Pearce`, `Audit.Statements.Batch24`: OK.
- nanoda on the frozen closure: 16849 declarations, no typechecker errors (1 cosmetic
  pretty-printer error, as always).
- `leanblueprint pdf`: builds; new entry `thm:rationalizable-two-player` in games.tex.
