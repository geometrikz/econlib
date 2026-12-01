# Review: behavioral round 62 (2026-12-01)

Module: `EconLean/Networks/DegreeLinkStable.lean`; frozen `Audit/Statements/BehavioralLXII.lean`.

Results: `degN_eq`, `linkN_eq` (own-link and total-link counts agree with Mathlib's degree and
edgeFinset.card); `exists_stable_three` (three agents, any utility f(own links, total links):
a pairwise stable network exists).

Check 1 (context-isolated adversarial reviewer): no MAJOR; verified the theorem by hand over the
four network shapes, and the (unformalized, clearly marked) remark that on three agents every
relabelling-invariant utility has this form. Minor fixed: full title for Jackson–Watts (2002).

Check 2: frozen file builds; `#print axioms` only propext, Classical.choice, Quot.sound;
leanchecker clean on both modules; leanexport + nanoda: 9878 declarations, no type errors.
Full `lake build EconLean` on the shared tree: completed (8702 jobs), no errors or warnings.
Blueprint: thm:jw-three-stable in chapters/behavioral.tex; pdf + web build clean.
