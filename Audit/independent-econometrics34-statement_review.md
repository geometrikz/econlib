# Independent statement review: `ARMAAutocov.lean` (econometrics34)

Reviewer: adversarial, context-isolated statement review. Read-only; no build run.

Files read: `EconLean/Econometrics/TimeSeries/ARMAAutocov.lean`, together with `LinearProcessAutocov.lean`, `MAAutocov.lean`, `YuleWalker.lean`, `ARMA.lean`, `PsiWeights.lean`, `PsiSummable.lean`, `PsiARMA.lean` and `WhiteNoise.lean`. Blueprint: `econometrics5.tex`, `sec:arma-autocov` (and the `thm:ar1-arma11-autocov` block it uses).

References checked: Hamilton (1994) §3.5–3.6 for ARMA(1,1), with γ(0) = σ²(1+θ²+2φθ)/(1−φ²), γ(1) = σ²(1+φθ)(φ+θ)/(1−φ²) and γ(j) = φγ(j−1) for j ≥ 2. Brockwell–Davis §3.3 for γ(h) = σ²Σψⱼψⱼ₊|h|.

## Summary

| Theorem | Verdict |
|---|---|
| `arma_causal_autocov` | OK (with NITs N1, N2) |
| `arma11_linAutocov_succ` | OK |
| `arma11_linAutocov_rec` | OK |
| `arma11_causal_witness` | OK (NIT N3) |
| Docstrings and blueprint | NITs N4, N5, N6 |

**No DEFECT found.** The file has no vacuous or contradictory hypotheses, no sign errors, no off-by-one lags and no cast errors.

## Definitions checked

- **`ARMA.IsARMA c φ w x`** is `∀ t, x t = c + Σ_{j : Fin (p+1)} φ j * x (t - 1 - j) + w t`. Lag j+1 carries coefficient φ_j, so with `w_t = Σ' j, θ j * ε (t - j)` this is exactly x_t = Σₖ φₖ x_{t−1−k} + Σⱼ θⱼ ε_{t−j}.
  - The cast `Fin → ℕ → ℤ` in `t - 1 - ↑↑j` is correct.
  - θ₀ is not normalised: the textbook model is θ₀ = 1, and `PsiARMA.lean` documents this. This is more general, not wrong.
  - Under `hq` the `tsum` is a finite sum, so the junk value for a non-summable `tsum` does not arise.
- **`ARMA.lagPoly φ z = 1 − Σⱼ φⱼ z^{j+1}`.** The hypothesis that every root has `1 < ‖z‖` is the standard causality (stationarity) condition on φ(z).
- **`psiW`** is the ψ-recursion ψⱼ = θⱼ + Σₖ φₖ ψ_{j−k−1}, i.e. ψ(z)φ(z) = θ(z), as `psiW_powerSeries` shows. This is correct.
- **`linProc ψ ε t ω = Σ' j, ψ j * ε (t - j) ω`** is correct.
- **`linAutocov σ2 ψ h = σ2 * Σ' j, ψ j * ψ (j + h.natAbs)`** is the Brockwell–Davis formula with |h| via `natAbs`.
- **`Autocov μ x γ := ∀ t s, ∫ x_t x_s = γ (t - s)`.** Combined with the evenness of `linAutocov` this gives the correct second-moment stationarity.
- **`IsWhiteNoise`** requires L², mean zero and E[ε_s ε_t] = σ²·1[s=t]. This is standard.

## Per-theorem review

### `arma_causal_autocov` — OK

**Hypotheses:**
- the root condition;
- θⱼ = 0 for j > q;
- `IsWhiteNoise μ ε σ2`;
- uniformly bounded noise `|ε t ω| ≤ K`;
- `IsFiniteMeasure μ`.

They are jointly satisfiable: the witness below instantiates them with nonzero σ² and a nontrivial MA part. None is contradictory.

**Conclusion:**
1. the pathwise ARMA recursion holds for x = linProc(psiW φ θ);
2. E[x_t] = 0;
3. `Autocov μ x (linAutocov σ2 ψ)`.

This is exactly the Brockwell–Davis §3.3 "method 1" result for a causal ARMA. The `linProc` term is definitionally the `∑' psiW j * ε (t - j)` form used in `arma_ma_isARMA_of_roots`, so the recursion conjunct is about the same process.

- **N1 (NIT, scope).** Bounded noise excludes Gaussian noise, and uniqueness of the stationary solution is not stated. Both are disclosed in the module header.
- **N2 (NIT, faithfulness of "second-moment stationary").**
  - The statement does not assert that x_t is integrable or square-integrable (`MemLp (x t) 2`). It asserts only equalities of Bochner integrals, which would be 0 for non-integrable functions.
  - The proof does go through dominated convergence, so the integrals are genuine and integrability is derivable. Even so, the exported statement is formally weaker than "is second-moment stationary".
  - Adding `∀ t, MemLp (x t) 2 μ` as a conjunct would close this.
  - Likewise, "covariance" is only meaningful for a probability measure. The hypothesis is `IsFiniteMeasure`, and the content holds there, but it is not literally a covariance.

### `arma11_linAutocov_succ` — OK

The statement is γ(n+1) = σ²aⁿ(a+b)(1+ab)/(1−a²) for the weights ψ₀ = 1, ψ_{j+1} = aʲ(a+b), with |a| < 1 and any b.

- At n = 0 this is Hamilton's γ(1) = σ²(φ+θ)(1+φθ)/(1−φ²) with φ = a and θ = b. Correct.
- Hand check: Σψⱼψ_{j+n+1} = aⁿ(a+b) + (a+b)²a^{n+1}/(1−a²) = aⁿ(a+b)(1+ab)/(1−a²). Correct, and the blueprint proof sketch matches.
- The lag cast `((n+1 : ℕ) : ℤ)` with `natAbs` is correct.
- Invertibility of b is correctly not required.
- Note: the statement is about the closed-form weight function, not `psiW` or the process. The link to `psiW` is `arma11_psiW_closed`, which is used in the witness. This is acceptable because the blueprint states the weights explicitly.

### `arma11_linAutocov_rec` — OK

The statement is γ(n+2) = aγ(n+1) for all n, i.e. γ(h) = φγ(h−1) for h ≥ 2. This matches Hamilton, with the correct range: it is not claimed at h = 1, where it fails for b ≠ 0.

### `arma11_causal_witness` — OK

Setup: a = 1/2, any b, Rademacher noise on `coins ℤ` (an `IsProbabilityMeasure` instance), σ² = 1.

- **Recursion.** It encodes x_t = ½x_{t−1} + ε_t + bε_{t−1} via `p := 0` and θ = (1, b, 0, …).
- **Stationarity.** It concludes `Autocov` for the concrete process. This is non-trivial: it is obtained by instantiating `arma_causal_autocov` with genuine white noise, nonzero σ² and K = 1.
- **Values.**
  - γ(0) = (1+b+b²)/(3/4) = (4/3)(1+b+b²). Hamilton: (1+b²+2·½b)/(1−¼). Correct.
  - γ(1) = (4/3)(½+b)(1+b/2). Correct.
  - γ(2) = γ(1)/2. Correct.

The witness is not trivial and agrees with its docstring.

- **N3 (NIT).** Unlike `ar1_causal_witness`, the conclusion does not re-export `IsWhiteNoise (coins ℤ) rad 1`, the bound `|rad| ≤ 1`, or the mean-zero conjunct. The proof does establish the first two internally (`hwn`, `hK`), and `h.2.1` (mean zero) is silently dropped. The docstring does not claim mean zero, so this is not a mismatch, only a slightly less self-documenting witness.

## Docstring and blueprint claims

- **N4 (NIT, stale and inconsistent docstrings in a dependency).**
  - The `LinearProcessAutocov.lean` header says "Only γ(0) is given for ARMA(1, 1)". That is now superseded by this file.
  - The same header says "on a probability space", while every Lean statement assumes only `IsFiniteMeasure`.
  - The `ARMAAutocov.lean` header correctly says "finite measure space".
- **N5 (NIT, blueprint dependency graph).** `thm:arma11-causal-witness` `\uses{thm:arma11-witness}`, and its proof sketch says "The root condition holds (Theorem arma11-witness)". The Lean proof actually takes the root condition from `ARMA.psi_summable_witness.1` in `PsiSummable.lean`, not from `ARMA.arma11_witness`. The mathematics is the same; only the dependency edge is wrong.
- **N6 (NIT, citations).** The header cites "Hamilton eq. 3.5.4–3.5.5 for γ(0), γ(1)". I could not verify these equation numbers here. They should be checked against the text, since Hamilton's §3.5 general recursion is stated for j > q. The formulas themselves are correct.
- **Other blueprint claims.**
  - `thm:arma-causal-autocov` matches the Lean, including the "bounded by K, finite measure space" qualifiers.
  - `thm:arma11-autocov` matches.
  - All `\uses` labels exist.

## Items specifically checked and found clean

- Vacuity: the hypotheses of `arma_causal_autocov` are instantiated non-degenerately by the witness, with σ² = 1 and b arbitrary.
- Quantifiers: `∀ ω` is placed outside the pathwise recursion, and `∀ t s` is in `Autocov`. Both are correct.
- Lags and casts: `t - 1 - j`, `t - j`, `natAbs` and `((n+1 : ℕ) : ℤ)` are all correct. There is no ℕ-subtraction truncation in any statement; `a^(j-1)` appears only under `j ≠ 0`.
- Signs: the lag polynomial is 1 − Σφz, and the MA part enters with a + sign, which matches Hamilton's convention.
