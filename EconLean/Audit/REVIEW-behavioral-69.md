# Review: behavioral round 69 (2026-12-01)

Module: `EconLean/Networks/MyersonExistence.lean`; frozen `Audit/Statements/BehavioralLXIX.lean`.

Results (Myerson 1977): graph-restricted game `restrictGame`, Myerson value `myerson` (Shapley value
of it, from Cooperative/Shapley.lean); `myerson_bonding` (equal bonding), `myerson_balanced`
(component balance), `myerson_iff` (component balanced + equal bonding ⇔ Myerson value), with
helpers `restrict_congr`, `restrict_decomp`.

Check 1 (context-isolated adversarial reviewer): no MAJOR; confirmed restrictGame is Myerson's
u^g and that no condition on u is needed. Minor addressed: header says existence covers
Myerson's coalition-only value functions, not JW's network-dependent v(g, C).

Check 2: frozen file builds; `#print axioms` only propext, Classical.choice, Quot.sound;
leanchecker clean on both modules; leanexport + nanoda: 10602 declarations, no type errors.
Full `lake build EconLean` on the shared tree: completed (8778 jobs), no errors or warnings.
Blueprint: thm:myerson-value in chapters/behavioral.tex (uses thm:myerson-network-unique).
