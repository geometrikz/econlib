# Review: GE/PelegUtility.lean (batch 26)

## What the file proves
- `exists_continuous_orderPreserving` / `pelegFun_lt`: for a monotone `SpaciousPref` strict preference (transitive, relatively open upper and lower contour sets, Peleg spaciousness), a continuous u with y ≻ x ⇒ u x < u y on the orthant.
- `measurable_pelegUtil`: a ↦ u_a is measurable into C(ℝ^ι, ℝ) when {a | x ≻ₐ y} is measurable.
- `pelegEconomy_exists_maxEquilibrium`: an equilibrium in maximal elements at p ≫ 0, in the core, with no completeness and no utility assumed. This is a special case of Schmeidler (1969).
- Witness: Bewley strict unanimity satisfies all hypotheses. `not_rational_strictUnanimity_bwV` shows no complete transitive relation agrees with its strict part on the orthant.

## Adversarial review (context-isolated, statements only)
Verdict: **no bugs**. The statements are sound and the hypotheses are jointly satisfiable by a genuinely incomplete strict preference. Because transitivity is required only of P, Schmeidler's 1971 completeness theorem does not apply. The reviewer found no redundancy among the hypotheses.

Concerns and how each was resolved:
1. **Attribution, Peleg.** Peleg assumes only open upper sections and gets an order-preserving function; open lower sections plus monotonicity are extra. *Fixed:* the docs and blueprint now say "an orthant variant in the spirit of Peleg (closer to Sondermann 1980)".
2. **Attribution, Schmeidler.** The economy theorem is a special case, because spaciousness is extra. *Fixed:* retitled "A special case of Schmeidler (1969)".
3. **Measurability.** The hypothesis was on R, but only P matters. *Fixed:* `measurable_rayU`, `measurable_pelegUtil` and `pelegEconomy_exists_maxEquilibrium` now assume `MeasurableSet {a | P (R a) x y}`. `measurableSet_P` (R ⇒ P) is kept and used by the witness.
4. **Certificate scope.** It required agreement on all of ℝ². *Fixed:* it now requires agreement only for x, y ≥ 0, which is stronger, and the three points are in the orthant.
5. **Wording.** The encoding relation `strictUnanimity` is complete but intransitive, and the incompleteness is in the strict part. *Fixed:* the module docstring says so.
6. **Witness strength.** Summing the utilities already gives an order-preserving utility. *Documented:* the witness certifies satisfiability by incomplete preferences and does not need the Peleg construction. A harder witness is possible future work.
7. **Minor.** There is no standalone "u strongly monotone" corollary; it is derived inside the economy theorem. Left as is.

## Mechanical checks
- `#print axioms` on 10 main declarations: all `[propext, Classical.choice, Quot.sound]`.
- `lake env leanchecker EconLean.GE.PelegUtility`: exit 0.
- nanoda on an export of the 6 main theorems: 49650 declarations, no typechecker errors (the single "Unable to print axioms" message is the usual pretty-printer note).
- No sorry; the file compiles with no warnings.
