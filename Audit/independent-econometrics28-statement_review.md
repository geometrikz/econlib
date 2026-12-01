# Statement review: Econometrics/Asymptotics/HC0HeteroPD.lean

Reviewer: independent econometrics statement audit (round 28). Scope: theorem statements and docstrings only; proofs are machine-checked and were not reviewed. Context read: HC0Heteroskedastic.lean (cell, cellSeq, zOf, ηOf, heteroQ, heteroQ_inv) and HC0Consistency.lean (hc0Var, hc0Meat, sampleGram, secondMoment, robustMeat, hc0Var_consistent).

## Verdict

**No defects found.** Every numerical claim checks out by hand against the cell table, and the design is a real heteroskedastic i.i.d. design. The witness gives a non-vacuous instance of `hc0Var_consistent`. There are three NITs, all about docstring wording or emphasis.

## Hand recomputation

Cells (each has probability 1/4), with zOf = ![0,0,1,1], ηOf = ![1,-1,1,-1], and ε = (1+z)η:

| j | z | η | ε | ε² |
|---|---|---|---|----|
| 0 | 0 | 1 | 1 | 1 |
| 1 | 0 | −1 | −1 | 1 |
| 2 | 1 | 1 | 2 | 4 |
| 3 | 1 | −1 | −2 | 4 |

- z ~ Bernoulli(1/2) and η ~ Rademacher, and they are independent (the four cells form their product).
- E[ε|z=0] = (1−1)/2 = 0 and E[ε|z=1] = (2−2)/2 = 0. So E[ε|x] = 0, which is stronger than the formalized E[xε] = 0.
- Var(ε|z=0) = 1 and Var(ε|z=1) = 4, which equals (1+z)². This is genuine conditional heteroskedasticity, and the variance is positive in every cell.
- Q = E[xxᵀ] = [[1, E z], [E z, E z²]] = [[1, ½], [½, ½]]. det Q = ¼ and Q⁻¹ = [[2, −2], [−2, 4]].
- Ω = E[ε²xxᵀ]: E ε² = (1+1+4+4)/4 = 5/2, E[ε²z] = 8/4 = 2 and E[ε²z²] = 2. So Ω = [[5/2, 2], [2, 2]]. ✓
- σ² = E ε² = 5/2. ✓
- Q⁻¹Ω = [[1, 0], [3, 4]], and (Q⁻¹Ω)Q⁻¹ = [[2, −2], [−2, 10]]. ✓ Its determinant is 20 − 4 = 16. ✓ The leading entry is 2 > 0, so the matrix is PD by Sylvester's criterion.
- σ²Q⁻¹ = (5/2)·[[2, −2], [−2, 4]] = [[5, −5], [−5, 10]]. ✓
- Cross-check with the binary-regressor formulas. The slope's robust variance is σ₁²/p + σ₀²/(1−p) = 4/½ + 1/½ = 10. The intercept's robust variance is σ₀²/(1−p) = 2. Both agree with the sandwich.

## Findings

1. **OK: the design is genuine i.i.d.** `cellSeq = Measure.infinitePi (uniformOn univ)` on Fin 4. The pairs (xᵢ, εᵢ) are measurable functions of the coordinate ωᵢ, so they really are i.i.d. The independence and identical-distribution hypotheses are stated about the actual pair process, so they are not vacuous.

2. **OK: the design is heteroskedastic in the canonical sense** (White 1980; Hayashi Assumption 2.3 together with conditional heteroskedasticity). As computed above, E[ε|z] = 0 and Var(ε|z) = (1+z)². Unlike `hc0_hetero_witness`, no cell has zero variance, so this fixes the singular-limit weakness of that witness. The docstring correctly labels the conditional-moment claims as informal ("informally, from the cell table"). Only E[xε] = 0 is in the statement, and that is the hypothesis `hc0Var_consistent` uses (Hayashi's orthogonality condition 2.3).

3. **OK: Q, Ω, σ², the sandwich limit and σ²Q⁻¹ are correct.** All of them match the hand computation. `heteroΩpd` matches its docstring.

4. **OK: the witness theorem is non-vacuous and connects to the real estimator.**
   - The conclusion restates all nine hypotheses of `hc0Var_consistent` as conjuncts, instantiated on this design. This shows they hold jointly on a probability space.
   - The limit statement is about `hc0Var`, the actual feasible estimator S⁻¹ŜS⁻¹ built from OLS residuals eᵢ = yᵢ − xᵢᵀβ̂ₙ. It does not use the true errors.
   - No hypothesis is trivially satisfied. `hrank` holds with det Q = ¼ ≠ 0, and the moment conditions are finite-support integrability facts. That is legitimate for a bounded design, not vacuity.

5. **OK: setting β = 0 is a meaningful witness, not a degenerate one.** OLS is regression-equivariant: replacing y by y + Xb shifts β̂ by b and leaves the residuals unchanged. So hc0Var does not depend on β, and β = 0 loses no generality. The y = ε regression still runs OLS on a nondegenerate design.

6. **NIT: the module docstring calls variances "standard errors".** It says "the classical standard error of the intercept is too large (5 vs 2)". Those numbers are asymptotic *variances*. The standard errors are √5 ≈ 2.24 and √2 ≈ 1.41. Suggested wording: "the classical asymptotic variance of the intercept is too large (5 vs 2)".

7. **NIT: the docstrings don't say that the slope variance coincides (10 = 10).**
   - Both limits give the slope variance 10. This is the known balanced-binary-regressor fact: with p = ½, σ²(1/p + 1/(1−p)) = σ₁²/p + σ₀²/(1−p), because both sides equal 2(σ₀² + σ₁²).
   - So the heteroskedasticity distorts only the intercept variance and the covariance. It does not distort the slope variance, which is usually the quantity White's correction is motivated by.
   - The claims as written are true: "intercept too large" and "covariance is wrong" are the only distortions claimed. But the remark "noise grows with the regressor" may lead a reader to expect a distorted slope SE.
   - Fix: add a one-line note, or use an unbalanced z (e.g. P(z=1) ≠ ½) if a slope distortion is wanted.

8. **NIT: "positive definite" and "classical formula" are not formalized, and the file doesn't flag them as informal.**
   - `hetero_sandwich_pd_det` proves only det = 16. Positive definiteness follows from that plus the (1,1) entry being 2 > 0, but no `Matrix.PosDef` statement exists, even though the module title and theorem name stress "positive-definite".
   - The final conjunct `(5/2) • heteroQ⁻¹ = [[5,−5],[−5,10]]` is matrix arithmetic, not the limit of a formalized classical variance estimator.
   - The companion file states that second caveat explicitly. This file's docstring drops it.
   - Neither claim is false. Suggested fix: mark both as informal or arithmetic, or add a `PosDef` lemma.

9. **OK: `hetero_pd_ne`** is a trivially true inequality between concrete matrices. Its docstring ("Q⁻¹ΩQ⁻¹ ≠ σ²Q⁻¹") is accurate given the identifications proved in the main theorem.

10. **OK: the reference to the earlier witness is accurate.** The module docstring describes `hc0_hetero_witness` as having zero error variance at z = 0 and a singular limit [[0,0],[0,2]]. That matches HC0Heteroskedastic.lean.
