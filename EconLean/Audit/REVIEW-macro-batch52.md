# Review: macro batch 52 (strong law of large numbers for finite Markov chains)

Module: `EconLean/Macro/DP/MarkovStrongLaw.lean`. Frozen statements are in `EconLean/Audit/Statements/MacroBatch52.lean` (`frozen_slln52_*`). The docstrings of `MarkovLLN.lean` and `Irreducible.lean` were also updated to point to the new a.s. result.

## Adversarial statement review (context-isolated agent, 2026-12-01)

**Round 1: no MAJOR findings.** The reviewer verified the following:
- `stepKernel` draws X_{n+1} from row X_n, matching the `Kernel.trajMeasure` index convention and `pathProb`.
- `pre n` and `Ex Q μ n` have the same domain, so there is no off-by-one.
- `integral_pre` and `pathMeasure_cylinder` give μ(x₀)Q(x₀,x₁)⋯.
- `strong_law` is non-vacuous (`isProbabilityMeasure_pathMeasure`), the a.s. quantifier sits outside `Tendsto`, and the 1/(n+1) normalisation is right.
- Irreducibility is the necessary hypothesis.
- The fourth-moment constant is uniform in μ.
- Employment: state 1 is unemployment, with limit s/(s+φ).

All MINOR findings were fixed:
1. "The cylinders determine the measure" is now flagged as π-λ and not formalized.
2. Norris Thm 1.10.2 was added to the citations.
3. Stale "not almost surely" claims in `MarkovLLN.lean` and `Irreducible.lean` now point to `MarkovSLLN.strong_law`.
4. The `pathMeasure` docstring notes that μ must be a distribution (negative entries would be clipped).
5. and 6. Docstrings now give the uniformity of `ex_mart_four` and the Markov property of `stepKernel`.

**Round 2: no MAJOR findings.** One cosmetic MINOR (the `ex_mart_four` docstring) was fixed.

## Machine checks
- The module compiles warning-free, and `lake build EconLean.Audit.Statements.MacroBatch52` succeeds.
- `#print axioms`: 24 declarations, all `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and for MacroBatch52.
- nanoda: 36,908 declarations, no typechecker errors (the usual 1 pretty-printer error).
