# Batch 33 review: sequential best-response dynamics in supermodular games

- Module: `EconLean/Games/SequentialBR.lean`
- Frozen statements: `EconLean/Audit/Statements/Batch33.lean`
- Blueprint: `thm:sequential-br` in `chapters/games.tex`

## Step 1: two context-isolated adversarial reviews (proofs stripped)

Both reviewers brute-forced the claims on random games with increasing differences and ties, and found 0 failures:

| Reviewer | Games | Runs | Starting points | Major issues |
|---|---|---|---|---|
| A | 4,000 | 84,398 | include non-bottom starts | none |
| B | 400 | 6,508 | — | one Major, about disclosure only |

Reviewer B's Major point was that the statements cover only the least and greatest best-response selections, and the file did not say so. It also flagged that the file had no concrete example. Both were applied:

- The module docstring now discloses the scope:
  - only the least and greatest selections are covered;
  - nothing is claimed from starts that are not below (or above) their best responses;
  - the setting is finite chains, pure strategies, and cardinal increasing differences.
- New witnesses:
  - `coordGame_simultaneous_cycle`: simultaneous best responses from (F,T) cycle.
  - `coordGame_seqLeastBR`: alternating sequential updating from (F,T) reaches (T,T).
  - `constGame_seqGreatestBR`: in a game where every profile is an equilibrium, greatest-BR updating from the bottom ends at the top, so the selection matters.
- New lemma `Fair.comp_equiv`, which gives round robin on any finite set of players.
- Citations are made specific: Topkis 1979 §3, Vives 2000 §2.5, Milgrom–Roberts Thm 8.
- The docstring now notes that `seqLeastBR_le_nash` needs no start hypothesis.

Two optional suggestions were not done: a quantitative step bound, and the ordinal (single-crossing) version.

## Step 2: mechanical checks

- Full `lake build`: 8374 jobs, 0 warnings.
- `#print axioms` on the headline and frozen theorems: only standard axioms.
- `leanchecker` on SequentialBR and Batch33: rc 0.
- nanoda: 9043 declarations, no typechecker errors (one cosmetic pretty-printer error).
- `leanblueprint pdf` builds.
