# Review record: behavioral round 54 (2026-11-30)

File: `EconLean/Networks/PublicGoods.lean` (Bramoullé–Kranton 2007, public goods in networks;
namespace `Econ.PublicGoodsNetwork`, distinct from `Partial/PublicGoods.lean`).
Frozen: `EconLean/Audit/Statements/BehavioralLIV.lean`. Blueprint: `thm:bk-specialized`.

## Check 1 (context-isolated adversarial reviewer)
No major issues. Nash definition, neighbour sum and maximal independent set match BK; boundary
cases (empty V, e ≤ 0, one agent) checked. Minors addressed in the docstring: `isNash_iff` holds
for every e; only single-peakedness of b(y) − cy is used (b need not be increasing); the quadratic
witness covers that weaker hypothesis only; "continuum" of complete-network equilibria needs ≥ 2
agents.

## Check 2
* Frozen statements compile against the library.
* `#print axioms`: 15 names, all `[propext, Classical.choice, Quot.sound]`.
* `leanchecker` on both modules: ok. `leanexport` + nanoda: 10231 declarations, no typechecker errors.
* Full `lake build EconLean` on the shared tree: success (8586 jobs), no warnings.
