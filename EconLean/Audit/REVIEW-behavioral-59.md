# Review record: behavioral round 59 (2026-11-30)

File: `EconLean/Networks/MyersonValue.lean` (namespace `Econ.NetworkAllocation`; Myerson 1977 /
Jackson–Wolinsky 1996: component balance + equal bonding determine the allocation rule).
Frozen: `EconLean/Audit/Statements/BehavioralLIX.lean`. Blueprint: `thm:myerson-network-unique`.

## Check 1 (context-isolated adversarial reviewer)
No major issues. Definitions match (component includes i; fairness via deleteEdges); `unique`
is not vacuous (the reviewer also solved CB+EB numerically for random v on |V| = 3, 4, a
sanity check only); `linkSplit` is the Myerson value of the link-counting game. Minors
addressed: docstring now says `unique` holds for any v (no component additivity needed) and
notes that `linkValue` on non-components counts half-links leaving the set.
Not formalized: general existence (the Myerson value).

## Check 2
* Frozen statements compile against the library.
* `#print axioms`: 11 names, all `[propext, Classical.choice, Quot.sound]`.
* `leanchecker` on both modules: ok. `leanexport` + nanoda: 10917 declarations, no typechecker errors.
* Full `lake build EconLean` on the shared tree: success (8656 jobs), no warnings.
