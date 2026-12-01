# Review: GE/AumannFiniteTypes.lean (batch 19)

Context-isolated adversarial review (statements vs Aumann 1964/1966, Hildenbrand 1974, MWG 3/17):
- No bugs, no vacuous or contradictory hypotheses. All 15 declarations OK.
- `relEconomyOn_core_of_finite`: correct specialisation of `relEconomyOn_core`; hagg excludes μ = 0.
- Witness `twoTypes_core`: both types carry mass 1/2; uTilt 0 and uTilt 1 genuinely differ; endowments -log a unbounded.
- Low-severity notes: (1) metric/Borel structure on finite K is superfluous but not restrictive (any finite set has a discrete metric);
  (2) MonotonePref in the closed-graph lemmas is a proof artefact (fixed: documented); (3) module docstring wording (fixed);
  (4) witness is a coarsening of the uTiltRel witness, acceptable.

Mechanical checks: #print axioms = [propext, Classical.choice, Quot.sound] for all 12 checked names;
leanchecker exit 0; nanoda: 49310 declarations, no typechecker errors (the usual "Unable to print axioms" only).
