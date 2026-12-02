# Review: macro batch 51 (asymptotic variance of Markov time averages)

Module: `EconLean/Macro/DP/MarkovVariance.lean`.
Frozen statements: `EconLean/Audit/Statements/MacroBatch51.lean` (`frozen_mvar51_*`).

## Adversarial statement review (context-isolated agent, 2026-12-01)

Round 1: no MAJOR. Checked against Meyn–Tweedie ch. 17: the Poisson equation direction `u − Qu = f − π·f`; `σ² = π(Q(u²) − (Qu)²)` = `π(u² − (Qu)²)` via `πQ = π`; the normalisation (n+1 terms, centred by (n+1)π·f, divided by n+1, any initial μ). The employment closed form `u*(1−u*)(1+λ)/(1−λ)` was re-derived by covariance sums (centred functions are λ-eigenvectors). The flip-chain zero was checked directly. The docstrings disclose that the distributional CLT and the strong law are not proved.
MINOR, all fixed:
1–2. `asymVar` takes an arbitrary `u`: the docstring now requires a Poisson solution, and `asymVar_indep` was added (any two solutions give the same σ²).
3–4. i.i.d. wording: X₁, X₂, … are i.i.d. π after an arbitrary X₀ ∼ μ, and full support is a convenience assumption.
5. The unproved comparative-statics claim ("persistence raises variance") was removed from the title. The doc notes that (1+λ)/(1−λ) is increasing in λ, and that this is not stated as a lemma.
6. "Variance σ²/n" became "mean squared deviation from π·f ≈ σ²/(n+1)".
7. The flip docstring cites the path-wise bound.
Not done (out of scope): the covariance-sum representation `Var_π f + 2Σ Cov`.

Round 2: no MAJOR. It confirmed `asymVar_indep` is correct and needs irreducibility. Two cosmetic MINORs were fixed: the flip docstring and line length.

## Machine checks
- Compiles warning-free; `lake build EconLean.Audit.Statements.MacroBatch51` OK.
- `#print axioms`: 22 declarations, all `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and for MacroBatch51.
- nanoda: 18,194 declarations, no typechecker errors (the usual 1 pretty-printer error).
