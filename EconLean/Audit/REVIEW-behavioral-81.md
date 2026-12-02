# Review: behavioral round 81 (Condorcet jury theorem, limit)
Module: EconLean/Behavioral/CondorcetJuryLimit.lean; frozen: Audit/Statements/BehavioralLXXXI.lean.
Check 1: isolated adversarial reviewer, no major issues (bound checked by hand at m = 0, 1;
1/2 ≤ p shown necessary for the bound; p = 1 fine). Minor header points fixed: rate claim
moved to one_sub_maj_le, 4^m identity attributed to Mathlib, bin_nonneg listed, scope stated.
Check 2: frozen statements build; #print axioms = propext, Classical.choice, Quot.sound;
leanchecker rc=0 on both modules; leanexport + nanoda: 12508 decls, no typechecker errors;
full `lake build EconLean`: success (9036 jobs).
Blueprint: thm:condorcet-limit in behavioral.tex (uses thm:condorcet-jury).
