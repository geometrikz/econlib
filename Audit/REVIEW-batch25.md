# Review record: batch 25 (three players: correlated vs independent rationalizability)

Module: `EconLean/Games/RationalizableThreePlayer.lean` (new). Header edits in `Games/Pearce.lean`
and `Games/RationalizableTwoPlayer.lean` (pointers to the new module).
Frozen statements: `EconLean/Audit/Statements/Batch25.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: no Major issues; both recomputed the example by hand (correlated ½/½ belief:
A = B = C = 4, D = 3; independent: B = (A+C)/2 forces p + q = 1, then B = 8pq ≤ 2 < 3), and
confirmed that `exists_isdMixed_not_rationalizable` genuinely refutes the two-player equivalence
for three players. Referee B also checked directly that no mixture of A, C, D strictly dominates B.

Findings applied:
- Stale "not formalized" notes in `Pearce` and `RationalizableTwoPlayer` headers now point here.
- Header explains the `Fin 4` strategy type (strategies 1–3 of players 0, 1 payoff-identical;
  collapses to the textbook 2×2×4 game), that players 0 and 1 are dummies, and that only n = 3 is
  treated (dummy players extend it; not formalized).
- Citations: FT Ch. 2; O–R §4.1 noted as using correlated beliefs (= `CorrRationalizable`);
  Brandenburger–Dekel.
- `halfHalf` docstring (no distinctness needed); B is a weak best response tied with A and C;
  `sum_profileProb_mul_two` hypothesis stated; witnesses named in the ∃ docstrings; docstrings
  added for helper lemmas; B fails at the first step.
- `RationalizableTwoPlayer` header: the claim that restricting mixed dominators to survivors gives
  the same surviving sets is now labelled "(standard; not formalized)".

Not applied: `Games/Rationalizability.lean` header (other thread's file) still says the two-player
converse and three-player failure are not formalized. Weakening `pureDev_threeGame` to lotteries
on σ 0, σ 1 only (optional).

## Step 2: mechanical checks

- Full `lake build`: 8234 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: within `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.RationalizableThreePlayer` and `Audit.Statements.Batch25`: OK.
- nanoda on the frozen closure: 16756 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:rationalizable-three-player` in games.tex.
