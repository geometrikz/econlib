# Review: batch 36, lattice of stable matchings (Conway; Knuth 1976)

File: `EconLean/Matching/StableLattice.lean`; frozen statements `EconLean/Audit/Statements/Batch36.lean`;
blueprint `thm:stable-lattice` (matching.tex).

## Content
- `knuth_lemma_gen` / `knuth_lemma`: opposition of interests along a stable matching.
- `stable_decomposition` (+ `prefSetM_maps`, `prefSetW_back`): Roth–Sotomayor decomposition lemma.
- `menJoin_isStable`, `menMeet_isStable` (Conway), with `*_isMatching`, `menMeet_comm`.
- Order: `MenPrefers` (pointwise men's order), `MenPrefers_antisymm`, lub/glb lemmas
  `menJoin_ge_left/right`, `menJoin_le`, `menMeet_le_left/right`, `le_menMeet`.
- Witness `latEx` (4×4, two independent 2×2 blocks): exactly four stable matchings
  (`latEx_stable_iff_four`), meet and join of `latNu₁`, `latNu₂` are the two other ones.

## Step 1: two context-isolated adversarial reviews (statements only, proofs stripped)
Both verdicts: minor issues, no false/vacuous/misdirected statement. Both brute-forced random
markets up to 4×4 and the example. Findings and resolution:
1. "Exactly four stable matchings" claimed but not proved: added `latEx_stable_iff_four` (kernel decide).
2. Decomposition docstring overstated what `stable_decomposition` alone gives: reworded, names the
   companion lemmas and how bijectivity follows.
3. "Lattice" claim but `MenPrefers` only a preorder: added `MenPrefers_antisymm`; header now says the
   bound lemmas need no stability and closure is `*_isStable`.
4. `knuth_lemma` excluded a man unmatched under ν: added `knuth_lemma_gen` (any ν-assignment or none).
5. Citation "Lemma 2.16 and Thm 2.16" inconsistent: now cites Roth–Sotomayor Ch. 2 without numbers.
6. Dual half of Conway (men's join = women's meet) not formalized: disclosed in header.
7. `menMeet` (some, none) ↦ none convention: docstring remark added.
8. Added the join example `latEx_menJoin`; removed redundant `latBot_stableNat`.

## Step 2: mechanical checks
- Full `lake build`: 8214 jobs, 0 warnings, no `sorry`.
- `#print axioms` on headlines: propext, Classical.choice, Quot.sound only.
- `leanchecker EconLean.Matching.StableLattice`: OK.
- nanoda (export of all StableLattice and Batch36 theorems): 8762 declarations, no typechecker errors
  (one expected pretty-printer message).
- `leanblueprint pdf`: builds.
- Comparator stand-in: frozen `Audit/Statements/Batch36.lean` compiles against the library.
