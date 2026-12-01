# Review: batch 44, Zhou's theorem on complete lattices

## Files
- `EconLean/Games/NashZhou.lean` (new)
- `EconLean/Games/NashTarski.lean` and `EconLean/Games/NashLattice.lean`: docstring pointers only
- `EconLean/Audit/Statements/Batch44.lean`: frozen statements, named `frozen_b44_*`
- Blueprint entry `thm:nash-zhou-complete` in games.tex

## What is formalized
- **`HasSubcompleteBR`** is Zhou's hypothesis. Each best-response set is nonempty and contains the sup and inf of every nonempty subset.
  - It implies `HasGreatestBR` and `HasLeastBR`.
  - With finite strategy sets, it holds automatically under QSM (`hasSubcompleteBR_of_finite`).
- **`nash_isLeast_upperBounds_complete`** and **`nash_isGreatest_lowerBounds_complete`** (Zhou 1994). Every set of pure equilibria has a least upper bound and a greatest lower bound *within the equilibrium set*, in the componentwise order.
  - No restriction on the number of players.
  - E = ∅ gives the least and greatest equilibria.
- **`nashCompleteLatticeOn`**: the equilibria form a complete lattice, with lemmas characterizing its order, `sSup` and `sInf`.
- **Finite-lattice corollaries**: `nash_isLeast_upperBounds_finite` and `nash_isGreatest_lowerBounds_finite`.

## Check 1: context-isolated adversarial statement review
- **Reviewer A: OK.**
  - It brute-forced 800 three-player games on the diamond lattice {0,1}² that satisfy the exact QSM and SC definitions. Every subset of equilibria tested had a least upper bound among the equilibria, with 0 failures. In 4 cases that bound differed from the componentwise join.
  - Cosmetic fixes it suggested, applied: a precise description of the proof map, and a corrected citation.
- **Reviewer B: minor.** It found all statements correct. It confirmed that `HasSubcompleteBR` holds on `Icc 0 1` for continuous payoffs.
  - Applied fixes:
    - The citation now separates Zhou from Milgrom–Shannon Thm. 12, and the unverified theorem number is dropped.
    - The sufficient condition is now stated as order usc plus QSM.
    - The claim to extend NashLattice is softened to "generalizes mathematically".
    - The NashLattice docstring now points to this file.
    - Added `nash_isGreatest_lowerBounds_finite`.
    - The header now notes that SC is over the full profile.

## Check 2: mechanical
- Full `lake build`: 8712 jobs, 0 warnings.
- `#print axioms`: only propext, Classical.choice and Quot.sound.
- `leanchecker EconLean.Games.NashZhou`: exit 0.
- nanoda: no typechecker errors.
- `leanblueprint pdf`: builds.

## Not formalized
- Deriving `HasSubcompleteBR` from order upper semicontinuity.
- A Lean bridge from NashLattice (finite chains) to this file.
