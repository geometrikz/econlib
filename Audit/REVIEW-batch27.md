# Review record: batch 27 (mixed-strategy minmax values)

Module: `EconLean/Games/MixedMinmax.lean` (new); header edit in `Games/MinmaxFolk.lean`.
Frozen statements: `EconLean/Audit/Statements/Batch27.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: every statement true and non-vacuous; `sInf` is over a nonempty, bounded-below
set and attained (no junk values); definition matches Fudenberg–Tirole §5.1.1 (independent
mixtures of the others, own coordinate irrelevant). Both recomputed matching pennies (matcher:
best reply |2q − 1|, pure minmax 1, mixed minmax 0).

Major (both referees): the header claimed the pennies witness shows that mixed punishments
enlarge the folk-theorem payoff set, but pennies is zero-sum, so neither set has a strictly
individually rational point. Fixed: claim restricted to "the inequality can be strict", and a
new non-zero-sum witness `pennyStag` with `exists_strictlyIR_mixed_not_pure` (profile `(1, 1)`
is strictly above both mixed minmax values but not above the matcher's pure minmax).

Minor/Nit applied: obstacle to the mixed-punishment Nash folk theorem restated (repeated-game
strategies here are pure; observability/indifference concerns the perfect folk theorem);
`isGreatest_bestPureDev` links the pure-reply max to FT's mixed-reply max; "guarantee" wording
replaced (minmax, not maxmin); `mixedMinmax` docstring says independent mixtures and that σ i is
irrelevant; correlated minmax and maxmin ≤ minmax listed as not formalized; stale "mixed minmax
not formalized" in `MinmaxFolk` header fixed; `mixedMinmax_congr`, `pureMinmax_congr` added.

Not applied: weakening hypotheses of `pennies_pureDev_sum`; removing the duplicate conjunct.

## Step 2: mechanical checks

- Full `lake build`: 8266 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Games.MixedMinmax` and `Audit.Statements.Batch27`: OK.
- nanoda on the frozen closure: 14631 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:mixed-minmax` in games.tex.
