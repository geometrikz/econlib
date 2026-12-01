# Independent statement review: LinearProcessSpectrum.lean (econometrics42)

Reviewed: `EconLean/Econometrics/TimeSeries/LinearProcessSpectrum.lean` (statements and docstrings only),
the definitions `specOf` (ARSpectrum.lean), `linAutocov`, `linProc`, `linProc_autocov`, `ar1_causal_witness`
(LinearProcessAutocov.lean), `Autocov` (YuleWalker.lean), and the blueprint section
"Spectrum of a linear process" in `blueprint/src/chapters/econometrics5.tex`.
References: Hamilton (1994) eq. 6.1.14; Brockwell and Davis (1991) Thm 4.4.1.

## Verdict

The Lean statements are correct and faithful. I found no defect in any Lean statement. There is one
blueprint defect (a broken `\uses` label) and four nits.

## Statement-by-statement

| Declaration | Verdict |
|---|---|
| `abs_le_tsum_abs` | OK. Trivial helper; hypothesis `Summable |ψ|` is needed and satisfiable. |
| `summable_abs_cross` | OK. Summability of `h ↦ Σⱼ |ψⱼ||ψ_{j+h+1}|`, starting at lag 1, which matches how `specOf` indexes the tail (`γ(h+1)`). |
| `linProc_specOf` | OK. LHS is `specOf (linAutocov σ2 ψ) ω = (1/2π)(γ(0) + 2Σ_{h≥0} γ(h+1) cos((h+1)ω))`, Hamilton's `(1/2π)Σ_{h∈ℤ} γ(h)e^{-ihω}` in real form for an even γ (`linAutocov` uses `h.natAbs`, so it is even). RHS `σ2/(2π)((Σψⱼ cos jω)² + (Σψⱼ sin jω)²)` equals `(σ²/2π)ψ(e^{-iω})ψ(e^{iω})` (Hamilton 6.1.14) and `|ψ(e^{-iλ})|² σ²/2π` (B&D 4.4.1 with white-noise input). Constant `2π` is in the right place, `σ²` is not squared, and no sign issue arises because the real form is invariant under ω ↦ −ω. The only hypothesis is `Σ|ψⱼ| < ∞`, the same as B&D 4.4.1. `σ2` is unrestricted, which is harmless because the identity is linear in `σ2`. |
| `linProc_specOf_nonneg` | OK. Needs `0 ≤ σ2`, which is correct and not vacuous. |
| `hasSum_inv_succ_sq` | OK. `Σ_{j≥0} 1/(j+1)² = π²/6`. |
| `zeta_spec_witness` | OK and non-trivial. The process `x_t = Σⱼ ε_{t−j}/(j+1)²` with bounded Rademacher noise (`ar1_causal_witness.1`, `.2.1`: white noise with σ² = 1 and |ε| ≤ 1) is a real, concrete process. The first conjunct ties `linAutocov 1 ψ` to that process through `Autocov`. ψ(z) = Li₂(z)/z is not rational, so the process is not an ARMA, as claimed. The closed form is the main theorem specialized to this ψ (with `1/(j+1)² * cos` rewritten as `cos/(j+1)²`). `s(0) = (1/2π)(π²/6)² = π⁴/(72π) = π³/72` is correct. |

## Independent numerical checks (numpy and mpmath)

I computed γ(h) = σ² Σⱼ ψⱼψ_{j+h} directly, as an explicit dot product for every lag, with ψ truncated at
J = 4000. I then compared `(1/2π)(γ0 + 2Σ_{h≥1}γ(h)cos hω)` with
`(σ²/2π)((Σψⱼcos jω)² + (Σψⱼsin jω)²)`, using σ² = 1.7 and ω ∈ {0, 1, 2.5, π}:

| ψ | max abs. difference |
|---|---|
| 1/(j+1)² | 3.3e-16 |
| 0.7^j | 4.4e-16 |
| random N(0,1)·3·0.8^j | 2.2e-15 |

A second run used an FFT-based autocorrelation with J = 200000. It covered σ² ∈ {1, 2.5}, ω ∈ {0, 0.3, 1, 2, π, −1.3, 7}, and the ψ sequences 1/(j+1)², 0.7^j, (−0.6)^j and N(0,1)/(j+1)^{1.5}. All differences were ≤ 9e-16.

Other checks:
- **Zeta s(0):** at 30 digits, (π²/6)²/(2π) = 0.430642731670830835770504375932 = π³/72. The truncated numeric sum gives 0.43064011; the gap of about 2.6e-6 is the expected tail from truncating at J = 2·10⁵.
- **Zeta at ω = 1:** the closed form |Li₂(e^{iω})/e^{iω}|²/(2π) = 0.1803509432 agrees with the series value 0.1803509432.
- **Geometric ψ = 0.7^j:** the result matches `ar1_specOf`, σ²/(2π(1 − 2a cos ω + a²)). At ω = 1 both sides give 0.216957446328.
- **Sign convention:** |Σψⱼe^{−ijω}|²/(2π) matches the real form.

## Findings

### DEFECT 1 (blueprint only): dangling `\uses` label
`thm:linproc-spectrum` has `\uses{..., thm:linproc-autocov}`. No such label exists. The theorem for
`linProc_autocov` is labelled `thm:linear-process-autocov` (econometrics5.tex, line 410). leanblueprint
will report the broken reference, and the dependency graph will be missing the edge. Also, that edge
belongs on `thm:zeta-spec-witness`, not on `thm:linproc-spectrum`. The witness uses `linProc_autocov`
for its first conjunct. `linProc_specOf` does not use it; it concerns only the function `linAutocov`.
Fix: change the label to `thm:linear-process-autocov` and add it to the witness's `\uses`. It can stay
on the main theorem as motivation if you want.

### NIT 1: the blueprint states the complex form, Lean does not
The blueprint theorem asserts `= (σ²/2π)|ψ(e^{−iω})|²` as part of the statement. Lean proves only
the real form. The Lean module docstring says this honestly ("Only the real form is stated"), but the
blueprint does not. Suggest adding "(the complex form is not stated in Lean)" or marking it as a remark.

### NIT 2: the witness docstring says "stationary", but the mean is not in the statement
`Autocov μ x γ` is `∫ x_t x_s = γ(t−s)`, a raw second moment. It is the autocovariance only because
E[x_t] = 0. That fact (`linProc_mean`) is not a conjunct of `zeta_spec_witness`, whereas
`ar1_causal_witness` does include it. The claim is true, but the statement as written does not record
weak stationarity. Suggest adding the conjunct `∀ t, ∫ x_t = 0` (via `linProc_mean`) or rewording the docstring.

### NIT 3: `linProc_specOf` does not mention a process
The theorem is a purely analytic identity about `specOf ∘ linAutocov`. Its name and the blueprint
sentence "the spectrum is ..." could be read as a statement about a process. The module docstring
connects them through `linProc_autocov`, so this is adequate. It is noted only for readers of the
blueprint, which does not mention the process in the theorem.

### NIT 4: scope
The hypothesis is absolute summability with bounded noise (inherited from `linProc_autocov`). That
matches B&D Thm 4.4.1 and Hamilton's 6.1.14 setting. It does not cover the square-summable L² theory.
The scope note in LinearProcessAutocov.lean already discloses this. No action needed.

## Checks that found nothing
- **Hypotheses:** none is vacuous or unsatisfiable. The witness shows all of them are met by a real, non-ARMA process.
- **Quantifiers:** ∀ ω in the witness conjuncts, and fixed ω in the main theorems. Both are correct.
- **Constants:** 2π in the denominator, σ² to the first power, the factor 2 on the one-sided cosine sum, and π³/72 are all correct.
- **Definition match:** `specOf` matches Hamilton's s_Y(ω) in real form, and `linAutocov` matches Hamilton 3.3.x / B&D (σ² Σψⱼψ_{j+|h|}).
