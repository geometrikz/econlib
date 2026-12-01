# Review: batch 24 (IncompletePreferences)

Context-isolated adversarial review (Schmeidler 1969, Mas-Colell 1974, Bewley, Peleg 1970, MWG): no bugs; statements sound and non-vacuous.
- maxDemand / IsMaxEquilibrium: the standard maximal-element concept; equals demand for complete preferences. P R y x = R y x ∧ ¬R x y loses no generality (pass Schmeidler's asymmetric ≻ as R).
- IsMaxEquilibrium.inCore: correct, no extra hypotheses.
- Concern (documented): prefEconomy_exists_maxEquilibrium assumes a measurable, continuous, strongly monotone strictly order-preserving utility, so it is a representation-based corollary of utilEconomy_core, much weaker than Schmeidler 1969 / Mas-Colell 1974. Docstrings now say the utility is assumed, that the strict part is forced to be acyclic, and give accurate Peleg/Levin attributions.
- Concern (documented): the Bewley strict relation is the asymmetric part of weak unanimity, larger than Bewley's strict unanimity, so maximality here is stronger.
- Cosmetic (documented): degenerate relations (e.g. equality) make every affordable bundle maximal. Only finitely many utilities, not a convex set of priors.
- Witness: every trader's preference is incomplete ((1,0) vs (0,1)); unbounded endowments; heterogeneous types.

Open: derive order-preserving utilities (Peleg/Levin), and Mas-Colell's non-transitive (cyclic) case via a direct fixed-point argument.

Mechanical: #print axioms standard on 14 names; leanchecker exit 0; nanoda: no typechecker errors.
