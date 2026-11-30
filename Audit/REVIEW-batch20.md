# Review record: batch 20 (rising choice sets, ordinal complements, monopoly pricing)

New files: `EconLean/Foundations/MonotoneCSJoint.lean`, `EconLean/Games/OrdinalSupermodular.lean`,
`EconLean/Partial/MonopolyCS.lean`, `EconLean/Audit/Statements/Batch20.lean`. Header-only edits to
`Foundations/MonotoneCS.lean` and `Games/SupermodularCS.lean` (pointers to the new files).
Blueprint: thm:milgrom-shannon-joint (foundations.tex), thm:ordinal-supermodular (games.tex),
thm:monopoly-cs (partial.tex).

## Check 1: two context-isolated adversarial statement reviews (proofs stripped, run in parallel)

Both reviewers found every theorem statement correct. Both flagged one Major, in a docstring/witness:
- Header claimed an "exponentiated coordination game" had ordinal but not cardinal complements; the
  witness `cubedCoord` actually cubed payoffs and still had increasing differences. Fixed: replaced
  by `kinkGame = kinkPhi ∘ kinkBase`, where `kinkBase` has increasing differences (gains 1, 2),
  `kinkPhi x = min (10x) (x/2 + 19/2)` is strictly increasing, and the composite has gains 10, 1:
  `kinkGame_ordinal` and `kinkGame_not_strategic` prove ordinal-but-not-cardinal. Unused Exp import dropped.

Minors fixed:
- `ordGame` docstring now says action 1 is strictly dominant (the example only separates definitions).
- `exists_greatestBR_fixed` / `exists_leastBR_fixed` docstrings reworded to match the statements.
- Stale "not formalized" remarks in MonotoneCS and SupermodularCS headers now point to the new files.
- Added `ordinal_greatest_nash_mono`, `ordinal_least_nash_mono`, `exists_monotone_greatest_nash_ord`,
  `exists_monotone_least_nash_ord` (header claimed monotonicity in τ).
- Citations softened: MS 1994 §4 (no Thm. 12), Vives Ch. 2, Topkis 1998 §2.8 for the theory,
  monopoly application called standard; Topkis 1978 / 1998 §2.8 added for the joint theorem.
- MonopolyCS: remark that `D ≥ 0`, `c ≥ 0` are not needed; witness that the price cap binds
  (cap 2 forces price 1, cap 3 allows 3, at cost 9/10 on grid {1, 3}).
- Remark that `HasOrdinalComplements` quantifies over full profiles, as `HasStrategicComplements` does.

Not done (nits): optional `0 ≤ D` hypothesis; 3-strategy ordinal witness with a moving best response.

## Check 2: machine checks

- Full `lake build`: 8150 jobs, warning-free.
- `#print axioms`, 25 library theorems + 7 frozen statements: only `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` on the four new modules: exit 0.
- nanoda on the exported closure: 9,226 declarations, no typechecker errors (usual cosmetic
  "Unable to print axioms" message).
- `leanblueprint pdf`: builds.
