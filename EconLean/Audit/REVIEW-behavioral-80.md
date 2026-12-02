# Review: behavioral round 80 (Condorcet jury theorem)
Module: EconLean/Behavioral/CondorcetJury.lean; frozen: Audit/Statements/BehavioralLXXX.lean.
Check 1: isolated adversarial reviewer, no major issues (maj_succ checked by hand at m = 0;
p < 1 and 0 < p shown necessary for strictness). Minor header points fixed: tail_succ /
tail_pred stated with j ≤ n, helpers listed, independence enters via the binomial formula,
odd juries only, limit not formalized.
Check 2: frozen statements build; #print axioms = propext, Classical.choice, Quot.sound;
leanchecker rc=0 on both modules; leanexport + nanoda: 9111 decls, no typechecker errors;
full `lake build EconLean`: success (9018 jobs).
Blueprint: thm:condorcet-jury in behavioral.tex.
