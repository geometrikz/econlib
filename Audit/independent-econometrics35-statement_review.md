# Independent statement review: ARYuleWalkerCausal.lean (econometrics35)

**File:** `EconLean/Econometrics/TimeSeries/ARYuleWalkerCausal.lean`
**Blueprint:** `econometrics5.tex`, section `sec:ar-yule-walker-causal`
**References:** Hamilton (1994) §3.4, eq. 3.4.29–3.4.30; Brockwell–Davis §3.3 (E[ε_u x_s] = σ²ψ_{s−u} for u ≤ s, else 0).
**Method:** read-only review of the statements and of the definitions they depend on (YuleWalker, LinearProcessAutocov, ARMAAutocov, MAAutocov, PsiWeights, PsiSummable, ARMA, WhiteNoise). No build was run.

## Definitions checked

- `IsWhiteNoise μ ε σ2`: each ε_t is in L², E ε_t = 0, and E[ε_s ε_t] = σ²·1[s = t]. Because E[ε_t²] = σ², this forces σ² ≥ 0, so a negative σ² cannot slip in.
- `linProc ψ ε t ω = Σ' j, ψ j * ε (t − j) ω`: the one-sided causal MA(∞), which matches Brockwell–Davis.
- `linAutocov σ2 ψ h = σ2 * Σ' j, ψ j * ψ (j + |h|)`: the standard formula, and even in h.
- `IsAR φ x ε`: x_t = Σ_{j<p+1} φ_j x_{t−1−j} + ε_t, where j = 0 is lag 1. So this is an AR(p+1), and the docs say so.
- `Innovation μ x ε σ2`: E[ε_t x_s] = 0 for s < t, and E[ε_t x_t] = σ². These are uncentred moments, which is harmless here because `linProc_mean` gives mean zero.
- `toeplitz γ i j = γ(i − j)`.
- `lagPoly φ z = 1 − Σ φ_j z^{j+1}`. The root condition "all roots have ‖z‖ > 1" is the standard causality condition.
- `psiW φ delta0`: ψ_j = δ_{j0} + Σ_k φ_k ψ_{j−1−k}·1[k+1 ≤ j]. This gives ψ_0 = 1, which is the correct AR ψ-recursion.

## Verdicts

| Declaration | Verdict | Notes |
|---|---|---|
| `integral_noise_mul_maProc` | OK | E[ε_u x^N_s] = Σ_{j≤N} ψ_j σ² 1[u = s − j]. This is correct for the truncated weights `truncW ψ N`. |
| `sum_cross_eq` | OK | Hypothesis `(s−u).toNat ≤ N`. When u ≤ s the sum collapses to σ²ψ_{s−u}. When u > s, `toNat` = 0 and the hypothesis is trivially true. Every term is still 0 because s − j ≤ s < u, so the `toNat` clamp does no harm. |
| `linProc_cross` | OK | RHS is `if u ≤ s then σ2 * ψ (s−u).toNat else 0`. This matches Brockwell–Davis §3.3 exactly. The `Int.toNat` is used only in the u ≤ s branch, where s − u ≥ 0, so it equals s − u. There is no hidden value at u > s: the result is 0, not σ²ψ_0. Hypotheses: white noise, a uniform bound K (which cannot be negative unless the hypothesis is unsatisfiable; the witness uses K = 1), and absolutely summable ψ. None is vacuous. |
| `linProc_innovation` | OK | Innovation holds with variance σ²ψ_0, which is correct for a general linear process: E[ε_t x_t] = σ²ψ_0. It equals σ² only when ψ_0 = 1. |
| `psiW_delta0_zero` | OK | ψ_0 = 1 for a pure AR. |
| `ar_causal_yule_walker` | OK | Conclusions: (i) `IsAR` holds pathwise for every ω, using `ar_ma_isARMA_of_roots` with the pointwise bound. (ii) `Autocov` with γ = linAutocov σ²ψ. (iii) `Innovation` with σ², the correct innovation variance since ψ_0 = 1. (iv) γ(h) = Σ_j φ_j γ(h−1−j) for h ≥ 1, which is Hamilton 3.4.30 with the indices shifted. (v) γ(0) = Σ_j φ_j γ(1+j) + σ², which is Hamilton 3.4.29. (vi) Γφ = (γ(1),…,γ(p+1)), and row i checks out: Σ_j γ(i−j)φ_j = γ(i+1). There are no sign or off-by-one errors. The γ is a specific, nontrivial function rather than one chosen by an existential. The root condition is satisfiable (see `psi_summable_witness`). |
| `ar1_yule_walker_witness` | NIT | The statement is genuinely non-vacuous: (1 − 1/4)γ(0) = 1 forces γ(0) = 4/3 ≠ 0, so a junk `tsum` = 0 cannot satisfy it. For ψ_j = 2^{−j} this agrees with γ(0) = Σ 4^{−j} = 4/3. **Docstring overclaim:** it says the process "satisfies all hypotheses of `ar1_autocov`", but the exported statement contains only `IsAR` and `Innovation`. `Autocov` and the two integrability hypotheses are proved inside the proof and then dropped. Either add `Autocov … (linAutocov 1 ψ)` as a conjunct or reword the docstring. A smaller point: the docstring names `ar1_autocov`, but the proof goes through `ar_causal_yule_walker`. |

## Module and blueprint

- **NIT (namespace):** the AR results `psiW_delta0_zero` and `ar_causal_yule_walker` live in `Econ.TimeSeries.MA`. The blueprint `\lean{}` names match this, so it is only a matter of taste.
- **NIT (blueprint `\uses`):** `thm:ar-causal-yule-walker` uses `thm:arma-causal-autocov`, but the Lean proof calls `linProc_autocov` directly, and that lemma belongs to `thm:linear-process-autocov`. It also calls `memLp_linProc` (under `thm:arma-causal-autocov`) and `summable_psiW_ar_of_roots` / `ar_ma_isARMA_of_roots` (under `thm:psi-summable`). Add `thm:linear-process-autocov` to `\uses` so the dependency graph is accurate.
- **NIT (citation):** the blueprint section cites Brockwell–Davis §8.1 only. The cross-moment result (`thm:linproc-innovation`) is Brockwell–Davis §3.3, which the Lean module header does cite.
- The blueprint statements otherwise match the Lean. The proof sketch's bound K²Σ|ψ_j| equals the Lean dominating constant `K * ((Σ'|ψ|) * K)`.
- The module header's claim that "Innovation with σ²ψ₀ … `Innovation` with `σ²`" is backed by the Lean. The claim "γ(0) = 4/3" follows directly from the stated `(1 − 1/4)γ(0) = 1`.
- **Scope:** bounded noise and a finite measure are stated honestly. Gaussian noise is excluded, and the docs say so.

## Summary

No DEFECTs. The core content is correct: the cross-moment formula, including the u > s case and the `toNat` handling, the innovation variance (σ²ψ_0 in general, σ² for an AR because ψ_0 = 1), and the Yule–Walker equations, which match Hamilton 3.4.29–3.4.30. There are four NITs:
1. The witness docstring claims "all hypotheses of `ar1_autocov`" but does not export `Autocov` or the integrability hypotheses.
2. The blueprint `\uses` is missing `thm:linear-process-autocov`.
3. The blueprint section is missing the Brockwell–Davis §3.3 citation.
4. AR results sit in the `MA` namespace (cosmetic).
