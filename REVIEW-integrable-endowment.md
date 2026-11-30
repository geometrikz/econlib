# Review: GE/IntegrableEndowment.lean (batch 14)

Check 1 (context-isolated adversarial reviewer vs Hildenbrand 1974 §2.1, Hart–Hildenbrand–Kohlberg 1974, Aumann 1966):
no WRONG or vacuous statements. Main theorem `exists_equilibriumDistribution_of_integrable` OK: marginal exactly ν,
a.e. demand at wealth p·e, explicit integrability, mean bundle = mean endowment; hypotheses e ≥ 0 a.s., e integrable,
∫e ≫ 0, strong monotonicity, joint continuity, no convexity. Witness (uTilt types, endowment -log a, Exp(1), provably
not essentially bounded) judged non-trivial.
Responses to recommendations:
1. Docstring overclaim -> main docstring, module header (new "Scope") and blueprint now say: distributional form
   (Hart–Hildenbrand–Kohlberg), compact utility family (Hildenbrand allows any measurable monotone preference field),
   Aumann-style allocations with unbounded endowments not derived here.
2. Allocation version missing -> stated as out of scope; planned as next batch.
3. `exists_truncStage` posEndow -> docstring explains it (closed demand graph on all of K × ℝ^ι; identity on support).
4. Global instance on volume.restrict (Icc 0 1) -> now a theorem, used locally in the logLaw instance.
5. Witness correlation -> docstring notes type and endowment are perfectly correlated.

Check 2: #print axioms: all 9 checked declarations [propext, Classical.choice, Quot.sound];
leanchecker EconLean.GE.IntegrableEndowment OK; nanoda: 46601 declarations, no typechecker errors
(only the usual "Unable to print axioms" note).
