# Independent statement review: `Econometrics/CramerRaoTwoParameter.lean`

Reviewer scope: theorem statements and docstrings only (proofs are machine-checked). Context read:
`cramerRao_gaussian_sample`, `sampleMean`, `sampleMean_witness` (CramerRaoSample.lean),
`cramerRao_gaussian_variance`, `variance_witness_crlb` (CramerRaoVariance.lean),
`variance_ssr_div`, `variance_witness` (NormalLinearVariance.lean).

## Verdict

**No statement DEFECTS found.** Every Lean statement is mathematically correct, its hypotheses can be
satisfied, and none is trivialized by Lean junk values (Bochner integral, `Var` of a non-L² function,
`n = 0`, `ℝ≥0` parameters). There are several **NITs**, all about the module docstring's prose.
The most significant is NIT 3: the docstring says the restriction argument is "exactly the content of
the diagonal information matrix", which is inaccurate. The restriction argument works for any
information matrix, and diagonality is what makes the restricted bound *sharp*. The file checks
sharpness only for the mean.

## Findings

1. **OK: `cramerRao_mean_unknown_variance` statement and its unbiasedness quantifier.**
   `hunb : ∀ t : ℝ, ∀ w : ℝ≥0, w ≠ 0 → E_{N(t,w)ⁿ}[T] = t` is the standard two-parameter notion of
   unbiasedness for `g(θ, v) = θ` over the full parameter space `ℝ × (0, ∞)`
   (Lehmann–Casella §2.6; Casella–Berger §7.3). `w ≠ 0` in `ℝ≥0` is exactly `w > 0`, so the
   degenerate `gaussianReal t 0 = δ_t` is correctly excluded. `hT : MemLp T 2` at the truth is the usual
   regularity condition. The conclusion `v/n ≤ Var` is `[I⁻¹]₁₁` for `I = diag(n/v, n/(2v²))`, which is correct.
   Junk-value check: if `T` were non-integrable at some `(t, w)`, the Bochner integral would be `0`, so
   `hunb` could hold vacuously only at `t = 0`. That makes the hypothesis slightly *weaker*, which only
   strengthens the theorem. `Var` cannot be the junk value `0` because `hT` is assumed. `n = 0` is
   excluded by `hn`.

2. **OK: `cramerRao_variance_unknown_mean` statement and its quantifier.**
   `hunb : ∀ t w, w ≠ 0 → E_{N(t,w)ⁿ}[T] = w` is the standard two-parameter unbiasedness for
   `g(θ, v) = v`. Non-integrability is impossible here, because a junk integral of `0` would have to equal `w ≠ 0`.
   The conclusion `2v²/n ≤ Var` equals `[I⁻¹]₂₂`, which is correct. The hypothesis is satisfiable for `n ≥ 2`:
   `s² = (n−1)⁻¹Σ(xᵢ − x̄)²` is unbiased for `v` at every `(t, w)` and is in L². (See NIT 5 on
   `n = 1`.)

3. **NIT (misleading prose): "which is exactly the content of the diagonal information matrix".**
   Both corollaries come from the one-parameter results by specialising the stronger hypothesis
   (`w := v`, resp. `t := θ`). The proofs are one line each, and the docstring honestly says they are
   "immediate from the one-parameter bounds (fix the other parameter at its true value)". The added
   clause attributing this to diagonality is wrong, though. Restricting to the slice gives the
   known-parameter bound `1/I_jj` for *any* information matrix, diagonal or not. By Schur complement,
   `[I⁻¹]_jj ≥ 1/I_jj` always, so that restricted bound is always valid but weaker in general.
   Diagonality is what makes the two coincide: it makes the restricted bound the *sharp*
   multiparameter bound, which is the claim "not knowing the other parameter costs nothing".
   The formal statements do not capture that sharpness claim. For the mean it is checked through
   `twoParameter_witness` (attainment in the two-parameter class). For the variance it is only asserted,
   and the Fisher matrix itself is never formalized. Suggested wording: "Both corollaries are
   immediate restrictions of the one-parameter bounds, valid whatever the information matrix. Because
   the matrix is diagonal, these restricted bounds coincide with the multiparameter bounds
   `[I⁻¹]_jj`. That coincidence is stated, not formalized; it is witnessed for the mean by
   `twoParameter_witness`."

4. **OK: `gaussianReal_eq_map_std`.** `N(θ, v) = Law(θ + √v·Z)`, `Z ∼ N(0,1)`, which is correct for every
   `v : ℝ≥0`, including `v = 0` (both sides are `δ_θ`). There is no hidden side condition.

5. **NIT: `cramerRao_variance_unknown_mean` is vacuous at `n = 1`.** `hn : 0 < n` allows `n = 1`. With a
   single observation and unknown mean, no unbiased estimator of `v` exists. If one did,
   `E_{t,w}T = (T ∗ φ_w)(t) = w` for all `t` and all `w > 0` would force `T` to be constant, and a
   constant cannot equal every `w`. This is a standard fact and is not formalized here.
   So the `n = 1` instance holds vacuously. This is harmless and mathematically correct, but the theorem
   has content only for `n ≥ 2`. No in-file witness shows that its hypothesis is satisfiable: `s²` is
   cited only through a different formal model (see NIT 7).

6. **OK: `memLp_sq_sub_gaussianReal`, `integral_sq_sub_gaussianReal`, `variance_sq_sub_gaussianReal`.**
   `(X−θ)² = v·Z²`, so `E = v` and `Var = v²·Var(Z²) = 2v²`. These are correct for every `v : ℝ≥0`
   (at `v = 0` both sides are 0). There is no junk risk: `MemLp` is proved, so `Var` is the genuine variance.

7. **NIT (citation precision): the `s²` remark.** `Econ.NormalLinear.variance_ssr_div` exists
   (NormalLinearVariance.lean:120). It states `Var(SSR/(n−k)) = 2σ⁴/(n−k)` under
   `IsUnit (XᵀX).det`, `σ ≠ 0` and `k < n`. With `k = 1`, `X = onesDesign` and `σ² = v`, this gives
   `2v²/(n−1)`, so the cited fact is correct. Two caveats:
   (a) it needs `n ≥ 2`, and the docstring's "`2v²/(n − 1) > 2v²/n`" omits that qualifier (at `n = 1`,
   Lean's `(n−1 : ℕ) = 0` and `x/0 = 0` would make the comparison false);
   (b) the result lives in the `stdG n`/`yObs` regression formalization, not in
   `Measure.pi (fun _ => gaussianReal θ v)`. No lemma here connects the two models or shows that `s²`
   meets `hunb` of `cramerRao_variance_unknown_mean`. The remark is a correct informal
   cross-reference, not a formal consequence. Wording like "(cf. … in the regression formalization,
   with one regressor and `n ≥ 2`)" would be more precise.

8. **OK: `knownMeanVar_efficient` is non-vacuous and correct for all `θ` and all `v > 0`.**
   The hypotheses are just `0 < n` and `v ≠ 0`, both satisfiable. The conjuncts are positive facts: L²,
   unbiasedness for `w` under `N(θ, w)ⁿ` for every `w > 0`, `Var = 2v²/n`, and the CR inequality.
   `Var(n⁻¹Σ(Xᵢ−θ)²) = n⁻²·n·2v² = 2v²/n`, which is correct. The unbiasedness conjunct matches
   `cramerRao_gaussian_variance`'s hypothesis with `μ := θ`, so this is a genuine attainment witness for
   the known-mean bound at every `(θ, v)`. It generalizes `variance_witness_crlb` (`μ = 0`, `v = 1`).
   The fourth conjunct is redundant given the third (minor).

9. **NIT (framing): "efficiency at every `(μ, v)`" in a file titled two-parameter.** `knownMeanVar n θ`
   depends on the true `θ`. It is not an estimator in the two-parameter model, and it does not satisfy
   `hunb` of `cramerRao_variance_unknown_mean`. The theorem docstring is accurate ("under every
   `N(θ, w)ⁿ`") and the header bullet says "the bound of `cramerRao_gaussian_variance`". However, the
   title, read next to the two-parameter corollaries, can suggest efficiency in the two-parameter model.
   It would help to say "efficiency in the known-mean submodel at every `(θ, v)`". Also, the title uses
   `μ` while the code uses `θ`.

10. **OK, with a minor NIT: `twoParameter_witness`.** It correctly shows that `sampleMean` is unbiased for `t`
    under every `(t, w)`, `w > 0`, and attains `v/n` at every `(θ, v)`. Together with
    `cramerRao_mean_unknown_variance`, this shows the two-parameter mean bound is sharp and non-vacuous.
    Minor: the statement omits the `MemLp` hypothesis-witness conjunct. It is obtained internally from
    `sampleMean_witness`, so it is not exhibited in the statement. The middle conjunct is redundant
    with the last.

11. **OK: citations.** Lehmann–Casella (2nd ed.) §2.6 covers the multiparameter information inequality, and
    `diag(n/v, n/(2v²))` is the correct normal Fisher information for `(θ, v)`. Casella–Berger
    Cor. 7.3.10 (the attainment characterization) is appropriate for the efficiency claims. The Fisher
    matrix is asserted in prose only, not formalized (see NIT 3).

12. **OK: edge cases overall.** `n = 0` is excluded everywhere it matters. `v = 0` and `w = 0` (Dirac
    laws) are excluded by `≠ 0` hypotheses where needed, and the lemmas without that hypothesis are true
    at `0` as well. No conclusion compares against a junk `Var`, because L² is either assumed or proved
    in each case. No hypothesis is unsatisfiable, except the `n = 1` case of the variance corollary
    (NIT 5), which is a true mathematical vacuity and not a Lean artefact.
