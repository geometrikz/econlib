# Review: batch 43, greatest and least equilibria on complete lattices

**Files:**
- `EconLean/Games/NashTarski.lean` (new)
- `EconLean/Games/NashLattice.lean` (docstring pointer only)
- `EconLean/Audit/Statements/Batch43.lean` (frozen statements, named `frozen_b43_*`)
- Blueprint entry `thm:nash-tarski` in games.tex

## What is formalized
Strategy sets are complete lattices. Payoffs are `ownPayoff u i a s`, quasisupermodular in `a`, with single crossing in `(a; s)`. Since `ownPayoff` ignores `s i`, this is the same as single crossing in `(a; s₋ᵢ)`.

- **Best responses:**
  - `bestResponse_inf_sup`: best responses rise in the strong set order.
  - `bestResponse_inf_sup_self`: at a fixed profile, QSM alone makes the best responses a sublattice.
- **Extremal equilibria:** `exists_greatest_nash` / `exists_least_nash` (Milgrom–Shannon Thm. 12, Vives 1990). Under `HasGreatestBR` / `HasLeastBR`, the greatest (least) fixed point of the extremal best-response map is the greatest (least) pure Nash equilibrium. These two hypotheses stand in for compactness and order upper semicontinuity.
- **Finite case:** `hasGreatestBR_of_finite` / `hasLeastBR_of_finite` (QSM only) and `exists_greatest_least_nash_finite`.
- **Comparative statics** (Milgrom–Roberts Thm. 6, Milgrom–Shannon Thm. 13):
  - `nash_le_of_bestResponse_up` / `le_nash_of_bestResponse_up`: if best responses rise from game u to game u', every equilibrium of u lies below the greatest equilibrium of u', and dually.
  - `paramPayoff`, `bestResponse_inf_sup_param`, `conditions_of_param`, `nash_le_greatest_nash_param`, `least_nash_le_nash_param`: the same result when the parametric condition is single crossing in `(a; (s, θ))`.
- **Witnesses:**
  - `coordGame2`: a coordination game on Bool. Its equilibria are exactly the diagonal profiles.
  - `capGame`: a game on Fin 3 with best response min(p, 1). Its equilibria are exactly (0,0) and (1,1); the greatest is (1,1), and ⊤ = (2,2) is not an equilibrium.

## Check 1: context-isolated adversarial statement review
- **Reviewer A: OK.**
  - Brute force: 300 random two-player games on {0,1}² that satisfy QSM and SC all had a greatest and a least equilibrium.
  - Minor findings, applied:
    - Dropped the `hs` hypothesis from the finite lemmas.
    - Docstrings for the BR maps now mention that the greatest/least BR must exist.
    - Module docstring now notes that SC is taken over the full profile.
  - Noted, not changed: the name `SingleCrossingOn`, which comes from batch 41.
- **Reviewer B: minor.**
  - Findings, applied:
    1. The coordGame2 extremal claims were vacuous: the comparison profiles were ⊤ and ⊥, so the order claims held trivially. Replaced by `capGame`, whose greatest equilibrium is interior.
    2. `hs` was redundant in the finite lemmas. Dropped.
    3. Comparative statics of extremal equilibria were missing. Added, including the parametric single-crossing bridge.
  - Not done:
    - An infinite witness for `HasGreatestBR`.
    - Zhou's complete-lattice theorem on general complete lattices.
    - The rationalizability characterization and convergence of BR dynamics.
- **Follow-up review of the new statements (reviewer B): OK.** It suggested the parametric bridge, which was added. A comparative-statics witness was not added.

## Check 2: mechanical
- Full `lake build`: 8694 jobs, 0 warnings. A name clash with `Games/SupermodularCS` was fixed by renaming to `nash_le_of_bestResponse_up`, `le_nash_of_bestResponse_up` and `greatestBRMap`/`leastBRMap`, and the frozen names now use the `frozen_b43_` prefix.
- `#print axioms`: only propext, Classical.choice and Quot.sound.
- `leanchecker EconLean.Games.NashTarski`: exit 0.
- nanoda: no typechecker errors.
- `leanblueprint pdf`: builds.
