# Review record: behavioral round 57 (2026-11-30)

File: `EconLean/Networks/CoAuthorStability.lean` (Jackson–Wolinsky co-author model: pairwise
stability; efficient networks are not pairwise stable for n ≥ 4). Frozen:
`EconLean/Audit/Statements/BehavioralLVII.lean`. Blueprint: `thm:jw-coauthor-unstable`.

## Check 1 (context-isolated adversarial reviewer)
No major issues. Pairwise stability matches JW (both endpoints via ordered pairs; weak
inequality for deletion; strict for addition), the 13/4 vs 3 numbers check, hypotheses are
minimal, and `pair_stable` shows the n ≥ 4 bound cannot be dropped. Minors addressed: added
`efficient_not_stable` (the efficiency link was previously only in the docstring); docstring
now says `matching_gain` states i's payoff, k's by symmetry. Noted: decidability instances are
classical here; utilities do not depend on the instance.

## Check 2
* Frozen statements compile against the library.
* `#print axioms`: 12 names, all `[propext, Classical.choice, Quot.sound]`.
* `leanchecker` on both modules: ok. `leanexport` + nanoda: 10398 declarations, no typechecker errors.
* Full `lake build EconLean` on the shared tree: success (8638 jobs), no warnings.
