# Batch 35 review: sequential best-response dynamics under ordinal complements

Module: `EconLean/Games/SequentialBROrdinal.lean`. Frozen statements: `EconLean/Audit/Statements/Batch35.lean`.
Blueprint: `thm:sequential-br-ordinal` in `chapters/games.tex`.

Docstring-only edits to earlier modules:
- `Games/SequentialBR.lean` (batch 33): citations and an ordinal pointer.
- `Games/OrdinalSupermodular.lean` (batch 20): `kinkBase` is no longer called a "coordination game", and the note now says action 1 is dominant.

## Step 1: two context-isolated adversarial reviews (proofs stripped)

Both reviewers confirmed the following:
- `HasOrdinalComplements` is Milgrom–Shannon single crossing, with both its weak and strict parts.
- The ten `_ord` statements are identical to the cardinal ones apart from the hypothesis.
- Brute force found 0 failures.
  - Reviewer A tested 2000 single-crossing games, half of them without increasing differences.
  - Reviewer B ran 41,900 best-response instances and 5000 games.
  - The weak part of single crossing alone fails, so the strict part is needed.

Both reviewers raised the same Major: the `kinkGame` witness is degenerate, because action 1 is strictly dominant. With two actions per player, any game with ordinal but not cardinal complements must have a dominant action or ties.

We fixed it by replacing the witness with `scGame`. It is a symmetric 3×3 game with these properties:
- ordinal but not cardinal complements;
- no ties in own payoffs;
- equilibria (1,1) and (2,2);
- from (0,0), the path goes (0,0)→(1,0)→(1,1).

The theorem `scGame_seqLeastBR` proves all of this, including that the limit is exactly (1,1).

Minors applied:
- "every main result" wording;
- Topkis cited, and the Vives citation unified to (1999) *Oligopoly Pricing*;
- the Milgrom–Roberts result described as a special case;
- a note that quasisupermodularity is automatic on chains;
- pointers added between files;
- the `kinkBase` docstring fixed.

## Step 2: mechanical checks
- Full `lake build`: 8528 jobs, 0 warnings.
- Axioms: standard only.
- `leanchecker` rc 0 on SequentialBROrdinal and Batch35.
- nanoda: 9075 declarations, no typechecker errors.
- `leanblueprint pdf` builds.
