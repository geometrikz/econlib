# Review: behavioral round 78 (asynchronous threshold dynamics converge)
Module: EconLean/Networks/AsyncMajority.lean; frozen: Audit/Statements/BehavioralLXXVIII.lean.
Check 1: isolated adversarial reviewer, no major issues (energy formula, need for A i i ≥ 0,
fairness quantifiers checked). Minor points fixed: header no longer overclaims
async_majority for unfair schedules; tie rule, keep-opinion variant (2·adj + id) and
integer weights stated; added selfInhibit_never_settles showing A i i ≥ 0 is needed.
Noted, not changed: energy_le assumes NoTies (not needed for weak decrease); no bound on
the number of revisions.
Check 2: frozen statements build; #print axioms = propext, Classical.choice, Quot.sound;
leanchecker rc=0 on both modules; leanexport + nanoda: 5416 decls, no typechecker errors;
full `lake build EconLean`: success (9002 jobs).
Blueprint: thm:async-majority in behavioral.tex.
