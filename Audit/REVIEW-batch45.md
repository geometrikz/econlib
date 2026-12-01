# Review: batch 45, point-rationalizable strategies lie between the extremal equilibria

## Files
- `EconLean/Games/PointRationalizable.lean` (new)
- `EconLean/Audit/Statements/Batch45.lean` (frozen statements, named `frozen_b45_*`)
- Blueprint entry `thm:point-rationalizable-bounds` in `games.tex`

## What is formalized
- **Definitions.**
  - `IsPointBRSet` is a best-response-closed set under pure point beliefs.
  - `PointRationalizable` is point-rationalizability in Bernheim's 1984 sense.
- **Main bounds** (`pointRationalizable_le_greatest_nash`, `least_nash_le_pointRationalizable`). This is a special case of Milgrom–Roberts 1990 Thm. 5 and Milgrom–Shannon 1994 Thm. 12, which are stated for the larger set of serially undominated strategies. It assumes complete-lattice strategy sets, QSM and SC, and greatest or least best responses, and allows any number of players. Every point-rationalizable strategy then lies between the components of the least and the greatest pure equilibrium.
- **Corollaries.**
  - `pointRationalizable_of_nash`, `isGreatest_pointRationalizable`, `isLeast_pointRationalizable`: the bounds are attained.
  - `pointRationalizable_eq_of_unique`: with a unique equilibrium, its strategies are the only point-rationalizable ones.
- **Witness: `rpGame`.** A game on Fin 4 with best response 0,1,1,2 and equilibria exactly (0,0) and (1,1). Action 2 is a best response, to 3, but the bound shows it is not point-rationalizable.

## Check 1: context-isolated adversarial statement review
- **Reviewer A: minor.**
  - Finding (moderate): the old `capGame` witness docstring falsely claimed that 2 is a best response, which made the witness trivial. **Fixed** by replacing it with `rpGame`, the reviewer's suggested Fin 4 game.
  - Finding: the attribution should say this is a special case. **Fixed.**
  - Finding: note that the definition is via BR-closed sets versus Bernheim's iterative definition, and repeat the HasGreatestBR caveat. **Both added.**
- **Reviewer B: minor.**
  - It brute-forced 12,000 Bool×Bool games that satisfy the exact QSM/SC definitions and found no counterexample. Both bounds were attained in every case. In 942 of the sampled games the rationalizable set was strictly larger than the set of equilibrium strategies.
  - Finding: the same false witness docstring. **Fixed.**
  - Finding: the attribution qualifier is needed for Milgrom–Shannon Thm. 12 too. **Fixed.**

## Check 2: mechanical
- Full `lake build`: 8724 jobs, 0 warnings.
- `#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker EconLean.Games.PointRationalizable`: exit 0.
- nanoda: no typechecker errors.
- `leanblueprint pdf`: builds.

## Not formalized
- The serially undominated / mixed-belief version of Milgrom–Roberts Thm. 5.
