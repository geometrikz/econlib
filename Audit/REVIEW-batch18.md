# Review record: batch 18 (rural hospitals for matching with contracts, one-shot deviation principle)

Modules: `Matching/ContractsRural`, `Games/OneShotDeviation`. Frozen statements:
`EconLean/Audit/Statements/Batch18.lean`. Header-only edits: `Matching/Contracts.lean` and
`Matching/ContractsLattice.lean`, whose "not formalized" notes now point to ContractsRural.

## Step 1: context-isolated adversarial review (proofs stripped)

Round 1: no Critical or Major findings. Minor points, all addressed:
- The LAD docstring now notes that `ncard` is meaningful only for finitely many contracts.
- The citations for the aggregate two-sided form now include Alkan 2002, Fleiner 2003 and Hatfield–Kominers 2017.
- New lemma `discPayoff_oneShot`: the left side of the one-shot condition is formally the payoff of the one-shot deviation. The "only if" direction now goes through it.
- New witness for the substantive "if" direction: grim trigger in the PD is subgame perfect because it passes the one-shot test after every history.

Round 2 (fresh reviewer): no Critical or Major findings. Minor points, all addressed:
- OSDP attribution changed to Mailath–Samuelson Prop. 2.2.1, the discounted repeated-game case of Fudenberg–Tirole Thm. 4.2.
- The unconfirmed "Thm. 8" numbering for Hatfield–Milgrom was dropped.
- The docstrings now say that "optimal/pessimal" is meant in the aggregate revealed-preference sense.
- The header now notes that with finitely many contracts, substitutes plus LAD already imply IRC (Aygün–Sönmez 2013). IRC is kept as a hypothesis for uniformity with the rest of the development.

Both reviewers confirmed the following:
- LAD matches Hatfield–Milgrom's definition.
- The equal-cardinality theorem is true and honestly scoped as the aggregate form. The per-agent statement is not encoded.
- The Bool witness has two distinct stable allocations and satisfies LAD on both sides.
- The one-shot condition correctly expresses "deviate at h only, then follow σ", including off-path histories.

## Step 2: mechanical checks

- Full build of the shared tree: 8118 jobs, green and warning-free.
- `#print axioms`: every headline theorem and frozen statement uses only `propext`, `Classical.choice` and `Quot.sound`.
- leanchecker: ContractsRural, OneShotDeviation and Audit.Statements.Batch18 all exit 0.
- nanoda: no typechecker errors (16,196 declarations). One cosmetic "Unable to print axioms" message.
- `leanblueprint pdf` builds, with entries in matching.tex and games.tex.
