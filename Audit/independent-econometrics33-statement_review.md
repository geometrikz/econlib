# Independent statement review: `LinearProcessAutocov.lean` (econometrics §3.3)

Reviewer: adversarial, context-isolated. Read-only review; no build was run.

Files read:
- `EconLean/Econometrics/TimeSeries/LinearProcessAutocov.lean`
- the definitions it uses: `MAAutocov.lean` (`IsWhiteNoise`, `maProc`, `ma_integral_mul`, `double_sum_collapse`), `YuleWalker.lean` (`IsAR`, `Autocov`), `WhiteNoise.lean`, `PsiWeights.lean` (`psiW`, `psiW_ar1`, `psiW_arma11`, `psi_ma_isARMA`) and `ARMA.lean` (`IsARMA`)
- the blueprint section `sec:linear-process-autocov` in `blueprint/src/chapters/econometrics5.tex`

References: Hamilton (1994) §3.3 (MA(∞), γ_j = σ² Σ ψ_{j+k} ψ_k), §3.4 (AR(1), γ_h = σ² φ^|h| / (1 − φ²)) and §3.5 (ARMA(1,1), γ_0 = σ² (1 + 2φθ + θ²) / (1 − φ²)); Brockwell–Davis Prop. 3.1.1.

## Overall verdict

I found **no DEFECTS**: no false, vacuous or mis-signed statements. Every headline formula matches the textbook. I found several NITs, all about scope or wording.

## Definitions

| Item | Verdict | Notes |
|---|---|---|
| `linProc ψ ε t ω = ∑' j, ψ j * ε (t - j) ω` | OK | This is one-sided (causal) and indexed correctly: lag `j` multiplies `ε_{t−j}`. `tsum` gives the junk value 0 when the series is not summable, but every theorem assumes `Σ|ψ| < ∞` and bounded ε, which make it summable (`summable_lin`). |
| `linAutocov σ2 ψ h = σ2 * ∑' j, ψ j * ψ (j + |h|)` | OK | This is Hamilton's 3.3.18 or B–D's σ² Σ ψ_j ψ_{j+|h|}. Under `Σ|ψ| < ∞` the product series converges absolutely, so the junk `tsum` value is never used. |
| `truncW ψ N = ψ · 1[j ≤ N]` | OK | This matches `range (N+1)` in `maProc ... N`, so there is no off-by-one (`maProc_truncW`). |
| `IsWhiteNoise` (used) | OK | It requires L², mean 0, and `E[ε_s ε_t] = σ²·[s = t]`. σ² is not constrained, but `E[ε_t²] = σ²` forces σ² ≥ 0. σ² = 0 is allowed and only gives trivial γ ≡ 0. The definition is not contradictory. |
| `Autocov` (used) | OK (NIT) | `Autocov` is the uncentred second moment `E[x_t x_s] = γ(t − s)`. It equals the autocovariance only because `linProc_mean` proves the mean is 0, and that justification is stated. |

## Theorems

| Theorem | Verdict | Notes |
|---|---|---|
| `truncW_vanish`, `maProc_truncW`, `summable_lin`, `tendsto_maProc_truncW`, `abs_maProc_truncW_le`, `aestronglyMeasurable_maProc`, `tendsto_truncW_autocov` | OK | These are correct auxiliary statements and match the blueprint lemma `lem:linear-process-trunc`. NIT: the blueprint proof sketch bounds by `|ψ_j| sup_k |ψ_k|`, while the Lean uses `|ψ_j| · Σ|ψ|`. Both are valid. |
| `linProc_integral_mul` | OK | The statement is `E[x_t x_{t+n}] = σ² Σ ψ_j ψ_{j+n}` for `n : ℕ`, with `[IsFiniteMeasure μ]` (more general than the "probability space" in the blueprint). The hypotheses can all hold together (see the witness). |
| `linProc_autocov` | OK | The statement is `E[x_t x_s] = σ² Σ ψ_j ψ_{j+|t−s|}`, which is Hamilton (3.3.18) and the white-noise case of B–D Prop. 3.1.1. Both orderings of `t` and `s` are covered, and `natAbs` makes γ even. NIT (scope, partly stated in the docstring): (i) the noise must be bounded pointwise and uniformly in `t`, `|ε_t(ω)| ≤ K` for all `ω`, not just a.e. This excludes Gaussian noise, which the docstring says. (ii) The ψ are one-sided. B–D's Prop. 3.1.1 uses two-sided ψ, j ∈ ℤ, and a general stationary input. (iii) Hamilton's mean-square theory needs only `Σψ² < ∞`, and here `Σ|ψ| < ∞` is assumed. All three restrict generality without making anything false. |
| `linProc_mean` | OK | `E[x_t] = 0` holds under the same hypotheses with a finite measure. |
| `ar1_linAutocov` | OK | The statement is `ψ_j = a^j`, `|a| < 1` ⇒ `γ(h) = σ² a^{|h|} / (1 − a²)`. This is exactly Hamilton §3.4. The condition `|a| < 1` is necessary, and the statement holds for every σ². `ψ_j = a^j` is `psiW` of the AR(1) (`psiW_ar1`), whose recursion is `x_t = a x_{t−1} + ε_t`, so the sign convention matches Hamilton's φ. |
| `arma11_linAutocov_zero` | OK (NIT) | The weights `if j = 0 then 1 else a^(j−1)(a+b)` agree with `psiW_arma11` (`ψ_0 = 1`, `ψ_{j+1} = a^j(a+b)`) for the model `x_t = a x_{t−1} + ε_t + b ε_{t−1}`. With a = φ and b = θ this is Hamilton's model `Y_t = φY_{t−1} + ε_t + θε_{t−1}`. Check: `1 + (a+b)²/(1−a²) = (1 + 2ab + b²)/(1−a²)`, which matches the textbook γ_0. `b` is unrestricted, which is correct (invertibility is not needed for the variance). The degenerate case `a = −b` gives σ², as it should. NITs: (a) The link to ARMA(1,1) exists only in the docstring. The theorem uses a literal closed-form ψ rather than `psiW (p := 0) (fun _ => a) θ`, and no lemma here rewrites one into the other, although `psiW_arma11` makes that a one-line bridge. (b) Only γ(0) is given. γ(1) = σ²(1 + ab)(a + b)/(1 − a²) and γ(h) = a^{h−1} γ(1) for h ≥ 1 are missing, and the docstring and blueprint say only "variance", so this is consistent. (c) There is no process-level ARMA(1,1) witness that combines `psi_ma_isARMA` with `linProc_autocov`. The theorem is pure algebra under `|a| < 1`, so it is not vacuous. (d) The "Hamilton §3.5" citation is loose: §3.5 treats ARMA(p, q) in general, and the explicit ARMA(1,1) γ_0 formula is standard (Box–Jenkins, and Hamilton's discussion of the ARMA(1,1) example). I could not check the exact equation number. |
| `ar1_causal_witness` | OK (NIT) | **The witness is genuinely non-vacuous.** Rademacher noise on `coins ℤ` is a real probability measure (`IsProbabilityMeasure` instance, an infinite product of fair coins). `integral_rad_mul` proves it is white noise with σ² = 1 > 0, and `|ε| ≤ 1` holds pointwise. So bounded white noise with σ² > 0 does exist, and the hypotheses of `linProc_autocov` can all hold together. The `IsAR (p := 0) (fun _ => 1/2)` it proves unfolds to `x_t = (1/2) x_{t−1} + ε_t` for every ω. That is the correct AR(1), obtained through `psi_ma_isARMA` with θ = δ_0, `psiW_ar1` and `IsARMA 0`. `γ(h) = (4/3)(1/2)^{|h|} = 1·(1/2)^{|h|}/(1 − 1/4)` is correct. NITs: (a) The conjunction does not export `IsWhiteNoise ... 1` or the bound (they stay internal as `hwn` and `hK`). `ma1_witness` exports the former. (b) It does not prove `Innovation` (`E[ε_t x_s] = 0` for s < t, `E[ε_t x_t] = σ²`), so it cannot be passed straight to `YuleWalker.ar1_autocov`. The header remark "in line with Yule–Walker" is only a numerical observation (γ(1) = γ(0)/2), not a Lean link. |

## Docstrings and blueprint

- The `LinearProcessAutocov.lean` module docstring is accurate. Its claims are backed by the Lean, and the stated scope (bounded noise, no L² theory) is honest. It says "on a probability space", while the Lean needs only `IsFiniteMeasure`; the Lean is more general, so this is harmless.
- NIT (stale cross-reference): the `MAAutocov.lean` docstring still says "the MA(∞) version γ(h) = σ² Σ ψ_j ψ_{j+|h|} needs L² convergence of the series and is not formalised here". `LinearProcessAutocov.lean` now formalises the bounded-noise case, so a pointer to it would help.
- The blueprint `thm:linear-process-autocov`, `thm:ar1-arma11-autocov` and `thm:ar1-causal-witness` match the Lean statements. The witness's `\uses{... def:yule-walker}` is fair, since `IsAR` comes from YuleWalker. "With ψ_0 = 1, ψ_{j+1} = a^j(a+b)" omits the words "ARMA(1,1) weights / via `psiW_arma11`", but the theorem title supplies them.
- The PsiWeights docstring correctly notes the indexing difference: θ_j is at lag j there, while `ARMA.lean` puts θ_k at lag k + 1. This file uses lag-j indexing consistently.

## Summary

- DEFECTS: none.
- NITs:
  1. The ARMA(1,1) theorem is tied to ARMA(1,1) only by its docstring. It does not use `psiW` or `psiW_arma11`, and there is no process-level ARMA(1,1) witness.
  2. Only γ(0) is given for ARMA(1,1).
  3. The scope is narrower than B–D Prop. 3.1.1 and Hamilton: bounded noise pointwise and uniformly in t, one-sided ψ, and absolute rather than square summability. The docstring discloses the bounded-noise restriction.
  4. The witness does not export `IsWhiteNoise` or `Innovation`. "In line with Yule–Walker" is informal.
  5. The `MAAutocov.lean` scope note is stale.
  6. The §3.5 citation for the ARMA(1,1) γ_0 is imprecise.
