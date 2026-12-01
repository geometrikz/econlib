# Review: batch 41, Milgrom–Shannon on lattices

**Files**
- `EconLean/Foundations/MonotoneCSLattice.lean`, which is new.
- `EconLean/Foundations/MonotoneCS.lean`, docstring changes only.
- `EconLean/Audit/Statements/Batch41.lean`, the frozen statements.
- Blueprint entry `thm:milgrom-shannon-lattice` in foundations.tex.

## What is formalized
- **`milgrom_shannon_lattice`** (Milgrom–Shannon 1994, Thm. 4). The choice set X is any lattice and T is any preorder. f is quasisupermodular and has single crossing iff argmax_S f(·,t) ≤ₛ argmax_{S'} f(·,t') for every pair of finite sets S ≤ₛ S' and every t ≤ t'. The order is Veinott's strong set order, stated with ⊓ and ⊔.
- **`argmax_sup'_inf'_mono`**. When S and S' are nonempty finite sublattices, the greatest and least maximizers are nondecreasing in (t, S).
- **Chain results.**
  - `quasiSupermodular_of_linearOrder`: on a chain, every f is quasisupermodular.
  - `latticeStrongSetLE_iff` and `singleCrossingOn_iff`: on a chain, the lattice definitions coincide with the chain-file definitions.
  - `milgrom_shannon_joint_of_lattice`: re-derives the chain theorem from the lattice theorem.
- **Witnesses on Bool×Bool.**
  - `xorPayoff`: not quasisupermodular, and its argmax is not ≤ₛ itself.
  - `topPayoff`: a positive witness.
  - `risePayoff`: a witness with a Bool parameter, whose maximizer jumps from (0,0) to (1,1) as t rises.

## Check 1: context-isolated adversarial statement review
Two reviewers ran in isolation and saw the statements only, with proofs stripped.
- **Reviewer A: OK.**
  - It brute-forced the iff on {0,1}² and on {0,1,2}², with T = {0,1}. That covered 93 and 4944 pairs (S, S'), 3000 + 150 + 400 payoffs, and found no counterexample.
  - Minor issues it raised, all now fixed:
    1. S and S' are not required to be sublattices. The docstring now says why this is harmless: sufficiency only needs x⊓y ∈ S and x⊔y ∈ S', and necessity is tested on two-point chains.
    2. The witnesses used a trivial parameter. `risePayoff` was added to cover a real one.
    3. A docstring was garbled; it is fixed.
    4. The claim "the chain theorem is the special case" had no proof. `milgrom_shannon_joint_of_lattice` now provides it.
- **Reviewer B: minor.** It found every statement correct. Its fixes are applied: the greatest/least-maximizer corollary, the xor docstring, and the MonotoneCS docstring.

## Check 2: mechanical
- `lake build` of the full library completed: 8652 jobs, 0 warnings.
- `#print axioms` shows only propext, Classical.choice and Quot.sound for all headline declarations.
- `leanchecker EconLean.Foundations.MonotoneCSLattice` exits 0.
- nanoda checked 8810 declarations with no typechecker errors. One "Unable to print axioms" pretty-printer error is expected.
- `leanblueprint pdf` builds.
- Frozen statements are in `Audit/Statements/Batch41.lean`: `milgrom_shannon_lattice`, `argmax_sup'_inf'_mono`, `quasiSupermodular_of_linearOrder`, and `xorPayoff_not_quasiSupermodular`.

## Not formalized
- Infinite choice sets, where maximizers may not exist (Milgrom–Shannon's compactness and upper semicontinuity hypotheses).
