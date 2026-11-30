# Review record: batch 21 (dominance solvability in supermodular games)

Files: `EconLean/Games/SupermodularISD.lean` (new), `EconLean/Audit/Statements/Batch21.lean`.
Blueprint: thm:supermodular-isd in games.tex (after thm:ordinal-supermodular).

## Check 1: context-isolated adversarial statement reviews (3 agents, proofs stripped)

Round 1 (two agents in parallel): all theorem statements correct and non-vacuous. Findings fixed:
- Major (both): the witness `coordBonus (-2)` has a strictly dominant action, so it did not exercise the
  theorem. Replaced by `quadGame` on {0,1,2,3} (payoffs 2·x·τ(y) − x², τ = 1, 9/5, 11/5, 12/5): no action
  dominant at the start, best responses 0 ↦ 1, else ↦ 2, unique NE (2,2), with
  `quadGame_complements`, `quadGame_nash`, `quadGame_unique`, `quadGame_dominance_solvable`.
- Header listed non-existent names; fixed.
- Citation: ordinal form credited to Milgrom–Shannon 1994 §4; Vives (1990) dropped from this file.
- Added `isd_extremal_nash` (extremal equilibria ARE the least/greatest survivors: IsLeast/IsGreatest).
- `exists_upperIter_nash` / `_lower` docstrings reworded ("some iterate is an equilibrium").

Round 2 (confirmatory agent on the revised file): no Major; witness numbers verified by hand
(two rounds of deletion: 0 and 3, then 1). Fixed:
- Removed the unproved claim that pure-dominance bounds imply mixed-dominance bounds; now says MR state
  the theorem with pure dominators and the mixed version is not formalized.
- "From some round n on" changed to "at some round n" to match the statements.
Not done (nits): exact round count `isd … 2 = {2}`; an ordinal-only dominance-solvable witness; a
non-singleton witness.

## Check 2: machine checks

- Full `lake build`: 8160 jobs, warning-free.
- `#print axioms` on 12 library theorems and 3 frozen statements: only `propext`, `Classical.choice`,
  `Quot.sound`.
- `leanchecker` on SupermodularISD and Audit.Statements.Batch21: exit 0.
- nanoda: 9,551 declarations, no typechecker errors (usual cosmetic pretty-printer message).
- `leanblueprint pdf`: builds.
