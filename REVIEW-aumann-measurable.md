# Review: batch 22 (PolishSubspace, PreferenceSpace, AumannMeasurable)

Context-isolated adversarial review (Aumann 1964/1966, Hildenbrand 1974 ch. 2, MWG 3/17): no bugs; statements faithfully formalize Aumann's existence and core-equivalence theorems for an arbitrary measurable assignment of continuous, strongly monotone, complete/transitive preferences.
- prefEconomy_core: economy built from the relations themselves; no convexity; ∫e ≫ 0 (Aumann 1966); full conclusion (existence p ≫ 0, nonempty core, core = WE).
- Measurability: per-bundle {a | x ≿ₐ y} measurable is implied by Aumann's joint measurability and equivalent to it under continuity and completeness.
- Concern (fixed): global MeasurableSpace instance on C(ℝ^ι,ℝ) duplicated Mathlib's ContinuousMap.measurableSpace, and measurable_continuousMap_of_eval reproved ContinuousMap.measurable_iff_eval. Now uses Mathlib's instance and lemma.
- Concern (fixed): measurability required for all x, y ∈ ℝ^ι; now only x, y ≥ 0.
- Concern (documented): Rational is required on all of ℝ^ι (library-wide convention); complete + transitive preferences are the MWG/Hildenbrand form (stated in the module docstring).
- Concern (kept): PolishSubspace asks joint continuity on all of K and every type in S (a.e. would do); harmless for the evaluation map used here.
- Concern (documented): witness (types jump at a = 1/2, non-convex, unbounded endowments) is genuine but, like any concrete example, also reachable from the parametrized theorem; docstring says so.

Mechanical: #print axioms standard on 20 names; leanchecker exit 0 on PolishSubspace, PreferenceSpace, AumannMeasurable; nanoda: no typechecker errors.
