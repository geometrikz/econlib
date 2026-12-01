# Review: behavioral round 71 (Granovetter threshold model)
Module: EconLean/Behavioral/GranovetterThreshold.lean; frozen: Audit/Statements/BehavioralLXXI.lean.
Check 1: isolated adversarial reviewer, no major issues. Minor header points fixed
(uniform_all needs no n ≥ 3; "at or below"; helper list; head-count/simultaneous note).
Not changed: n ≥ 3 in uniform_perturb is stronger than needed (n = 2 also works).
Check 2: frozen statements build; #print axioms = propext, Classical.choice, Quot.sound;
leanchecker rc=0 on both modules; leanexport + nanoda: 4104 decls, no typechecker errors;
full `lake build EconLean` on shared tree: success (8934 jobs).
Blueprint: thm:granovetter-threshold in behavioral.tex.
