# Batch 51 review: supermodular games on chains with upper semicontinuous payoffs

## Files
- New: `EconLean/Games/NashZhouUSC.lean`.
- Edited: pointer docstrings in `NashTarski.lean` and `NashZhou.lean`.
- Frozen statements: `EconLean/Audit/Statements/Batch51.lean` (`frozen_b51_*`).
- Blueprint: `thm:nash-zhou-usc` in `games.tex`.

## Content
Each player's strategy set is a complete chain with the order topology, such as `[0, 1]`.
- `hasSubcompleteBR_of_usc`: if each payoff is upper semicontinuous in the player's own strategy, the best-response sets are nonempty and closed, so they are subcomplete. This is the existence hypothesis that batches 43–44 took as an assumption.
- `nash_complete_of_usc` (Zhou on chains): add single crossing in (own strategy; others' strategies). Then greatest and least pure equilibria exist, and every set of equilibria has a least upper bound and a greatest lower bound among equilibria. Quasisupermodularity holds automatically on a chain.
- Witness `compGame` on `[0,1]²`, with `u_i = s_i s_{−i} − s_i²/2`:
  - it meets every hypothesis (`usc_witness`);
  - its equilibria are exactly the diagonal (`compGame_isNash_iff`);
  - the main theorem instantiates on it (`compGame_extremal`).
- Witness `jumpGame` (payoff `a` for `a < 1`, and 0 at 1):
  - it has no best response (`no_bestResponse_witness`);
  - its payoff is not upper semicontinuous (`jumpGame_not_usc`);
  - it has no Nash equilibrium (`jumpGame_no_nash`).

## Check 1: two context-isolated adversarial reviews (statements only)
Neither review found an error. Both confirmed:
- the variables in which single crossing is stated;
- that upper semicontinuity is needed only in the player's own strategy;
- the complete-lattice clauses, including the case `E = ∅`.

One reviewer compiled a probe to check that the instances on `Icc` resolve.

Fixes made in response:
- **Citation scope.** Zhou's theorem covers complete lattices and supermodular games. The header now says this file is the ordinal form, restricted to chains. It also records why the chain restriction matters: off chains, upper semicontinuity alone does not give subcomplete best responses (counterexample in the header).
- **Wording.** "Holds automatically only for finite" now reads "which they derive only for finite".
- **Necessity witness.** It now also proves that the payoff is not upper semicontinuous and that no equilibrium exists.
- **Instantiation.** Added `compGame_extremal`, which applies the main theorem to the witness.
- **Stale cross-references.** Updated in `NashTarski.lean` and `NashZhou.lean`.

Open caveats:
- General complete lattices are not covered: that case needs quasisupermodularity together with order upper semicontinuity.
- Compact non-interval subsets of ℝ are not covered, because they lack a `CompleteLinearOrder` instance.

## Check 2: machine checks
- Full `lake build`: 8990 jobs, 0 warnings.
- `#print axioms`: only the standard axioms.
- `leanchecker`: exit 0 on both modules.
- nanoda: 11294 declarations checked, no typechecker errors.
- `leanblueprint pdf`: builds.
