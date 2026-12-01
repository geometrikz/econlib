# Review: behavioral round 72 (Granovetter comparative statics)
Module: EconLean/Behavioral/GranovetterComparative.lean; frozen: Audit/Statements/BehavioralLXXII.lean.
Check 1: isolated adversarial reviewer, no major issues. Minor header points fixed
(head-count vs share thresholds, who joins, "no gap" label reworded as an informal
paraphrase). Noted, not changed: outcome_le_card / outcome_eq_zero_iff are near-trivial.
Check 2: frozen statements build; #print axioms = propext, Classical.choice, Quot.sound;
leanchecker rc=0 on both modules; leanexport + nanoda: 2583 decls, no typechecker errors;
full `lake build EconLean` on shared tree: success (8938 jobs).
Blueprint: thm:granovetter-comparative in behavioral.tex.
