# Review: batch 52 — serially undominated strategies on complete lattices

Files: `EconLean/Games/SeriallyUndominatedLattice.lean` (new), `EconLean/Games/PointRationalizable.lean` (header
pointer only), frozen statements `EconLean/Audit/Statements/Batch52.lean`, blueprint
`thm:serially-undominated-lattice` in `chapters/games.tex`.

## Content
Milgrom–Roberts (1990) Thm. 5, ordinal form (Milgrom–Shannon 1994 §4), on arbitrary complete lattices with
`HasGreatestBR`/`HasLeastBR` in place of order usc in the own strategy:
- MR dominance: `UndominatedIn`, `undomStep` (= U(R), dominator from the whole set), `serialUndom u n` (= Uⁿ(S)),
  `SeriallyUndominated` (∃ R ⊆ U(R) containing a; greatest post-fixed point of U).
- Key lemma `lt_ownPayoff_inf_of_not_le` (a ≰ greatest BR b̄ to x ⇒ a ⊓ b̄ strictly beats a against all z ≤ x) and dual.
- `serialUndom_le_iterate` / `iterate_le_serialUndom`: round-k survivors lie in [L^k(⊥), Ḡ^k(⊤)].
- `seriallyUndominated_le_greatest_nash`, `least_nash_le_seriallyUndominated`, `isGreatest_/isLeast_seriallyUndominated`,
  `seriallyUndominated_iff_of_unique`.
- Finite games: `seriallyUndominated_iff_forall_mem_serialUndom` (notions coincide), `exists_serialUndom_extremal`
  (from some round on, extremal survivors = extremal equilibria), `exists_serialUndom_eq_of_unique` (dominance solvable).
- Witness `rpGame` (Fin 4 chain): 3 eliminated in round 1, 2 survives round 1 (BR to 3) but not round 2; SU = {0,1}.

## Check 1: context-isolated adversarial review (two independent referees, proofs stripped)
Both: **no errors**; all statements true as written and non-vacuous; key lemma directions verified by hand; witness
genuine (exactly two-step elimination). Concerns raised and resolution:
1. `SeriallyUndominated` is the greatest post-fixed point, which can be smaller than ⋂ₙ Uⁿ(S) in infinite games
   (Lipman 1994; Dufwenberg–Stegeman 2002), so on infinite lattices the bound is weaker than MR's. **Fixed (docs)**:
   module doc, theorem docstring and blueprint now say this explicitly and note MR's order continuity in the others'
   strategies is not assumed. **Added** `seriallyUndominated_iff_forall_mem_serialUndom`: in finite games the two
   notions coincide (rounds stabilize), so the finite-round theorems are about serially undominated strategies.
2. "Limit of the transfinite iteration" claim unproved: **reworded** as a remark, not proved.
3. `undomStep` (dominator from whole set) differs from `Strategic.isd` (dominator from surviving set) used in
   `Games/SupermodularISD`: **header reworded**, no longer equates the two; no relating lemma.
4. Citation: Milgrom–Shannon "Thm. 12" changed to "§4"; finite-rounds theorem labelled "finite-game form of Thm. 5".
5. `exists_serialUndom_eq_of_unique`: redundant `hx` **dropped** (equilibrium existence derived).
6. Witness now states elimination at round 2 explicitly (`2 ∉ serialUndom rpGame 2 i`) instead of ∃ n.
Not done (recorded under "Not formalized"): an infinite/non-chain witness; ⋂ₙ bound under order continuity; mixed
dominance on lattices; weakening `z ≤ x` to the others' coordinates (optional).

## Check 2: machine checks
See results appended below.
- Full `lake build` of the shared tree (9006 jobs): exit 0, 0 warnings.
- `#print axioms` on all 14 `frozen_b52_*`: only propext, Classical.choice, Quot.sound.
- `leanchecker` on `EconLean.Games.SeriallyUndominatedLattice` and `EconLean.Audit.Statements.Batch52`: exit 0.
- nanoda over the export of all `frozen_b52_*` (10083 declarations incl. dependencies): no typechecker errors
  (the usual single "Unable to print axioms" pretty-printer message).
- `leanblueprint pdf`: exit 0.
- No `sorry`; all lines ≤ 100 characters.
