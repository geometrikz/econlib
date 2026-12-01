# Review: behavioral round 68 (2026-12-01)

Module: `EconLean/Networks/PublicGoodsStability.lean`; frozen
`Audit/Statements/BehavioralLXVIII.lean`.

Results (Bramoullé–Kranton stability under best-response dynamics): `br_eq_spec`, `br_br_eq`
(from within ρ = e/(2(|V|+1)) the dynamics reach the specialized profile in two rounds),
`stable_of_two` (S independent, every non-specialist with ≥ 2 specialist neighbours ⇒ stable),
`pair_not_stable` (two linked agents: (e, 0) not stable).

Check 1 (context-isolated adversarial reviewer): no MAJOR; br_br_eq and the pair example checked
by hand. Minors addressed in the header: stability is attraction only (as in BK); br is the best
response under single-peakedness. Necessity direction not formalized (stated).

Check 2: frozen file builds; `#print axioms` only propext, Classical.choice, Quot.sound;
leanchecker clean on both modules; leanexport + nanoda: 13768 declarations, no type errors.
Full `lake build EconLean` on the shared tree: completed (8764 jobs), no errors or warnings.
Blueprint: thm:bk-stable in chapters/behavioral.tex (uses thm:bk-specialized); clean build.
