# Independent statement review: InnovationBound.lean and ARSpectrum.lean

Scope: `EconLean/Econometrics/TimeSeries/InnovationBound.lean` and `ARSpectrum.lean`, checked against their dependencies
(`YuleWalker.Autocov/Innovation`, `acf`, `pacf2`, `ar2_causal_pacf2`, `ar_causal_yule_walker`, `linAutocov`,
`ar1_linAutocov`, `ar1_causal_witness`, `IsWhiteNoise`, `maSpec`/`maAutocov`, `ARMA.lagPoly`) and against blueprint
sections `sec:innovation-bound` and `sec:ar-spectrum` (econometrics5.tex). Read-only review; nothing was built or edited.

**Overall: no DEFECT found. All stated formulas are correct. Some NITs (mostly about docstrings and the blueprint).**

## Definitions used

- `Autocov μ x γ := ∀ t s, E[x_t x_s] = γ(t − s)`. These are uncentred second moments. Every process the files use has mean zero, so this matches γ.
- `Innovation μ x ε σ2 := (∀ t s, s < t → E[ε_t x_s] = 0) ∧ ∀ t, E[ε_t x_t] = σ²`. It is quantified over all t, and the
  proofs use it only at t = 1 (`hinn.2 1`, `hinn.1 1 0`). The hypothesis is therefore stronger than the proofs need, but it is
  not vacuous: the causal AR(p+1) satisfies it (`ar_causal_yule_walker`, conjunct 3), and Rademacher noise is a concrete
  instance. It is not contradictory with the other hypotheses: `hεε : E[ε_1²] = σ²` is a separate assumption, and the two
  agree for a causal linear process with ψ₀ = 1.
- `acf γ h := γ h / γ 0`.
- `lagPoly φ z = 1 − Σ φ_j z^{j+1}`, and `hroots` requires every root to satisfy |z| > 1. This is the standard causality condition with the correct sign.
- `specOf γ ω := (1/2π)(γ 0 + 2 Σ'_{h≥0} γ(h+1) cos((h+1)ω))`.

## InnovationBound.lean

| Theorem | Verdict | Notes |
|---|---|---|
| `innovation_quadratic` | OK | I checked the expansion by hand: E[(a x₁ − b x₀ − a ε₁)²] = a²γ0 + b²γ0 + a²σ² − 2abγ1 − 2a²·σ² + 2ab·0 = (a²+b²)γ0 − 2abγ1 − a²σ². It matches the Lean statement. The integrability hypotheses are quantified over all t, s, which is stronger than needed but harmless. |
| `innovation_var_le` | OK | (a,b) = (1,0) gives σ² ≤ γ(0), which is the canonical bound (Hamilton §4.2: the one-step MSE is at most the variance). |
| `innovation_acf1_sq_lt` | OK | (a,b) = (γ0, γ1) gives γ0(γ0² − γ1² − γ0σ²) ≥ 0. With γ0 ≥ σ² > 0 this yields γ1² ≤ γ0² − γ0σ² < γ0², so ρ(1)² < 1. The hypothesis σ² > 0 is genuinely needed: x_t ≡ Z with ε ≡ 0 has ρ(1) = 1. |
| `ar_causal_acf1_sq_lt` | OK (NIT) | Correct instantiation of `ar_causal_yule_walker` and `memLp_linProc`. The hypotheses (IsFiniteMeasure, bounded noise) are inherited from `ar_causal_yule_walker`, so the result is narrower than the general Gaussian or L² white-noise case. The hypotheses are satisfiable (Rademacher noise). NIT: `hσ` is not needed for the conclusion in Lean, because σ² = 0 gives γ ≡ 0 and Lean then evaluates acf to 0/0 = 0. It is harmless. |
| `ar2_causal_pacf2'` | OK | It discharges `hne` of `ar2_causal_pacf2` by `.ne` of the strict bound. `φ 1` is φ₂ in 0-indexing, as the docstring says. The claim that it holds "without assuming ρ(1)² ≠ 1" is backed by the Lean, apart from the inherited bounded-noise and σ² > 0 hypotheses. |

**Blueprint NIT (thm:innovation-quadratic):** the blueprint lists only the t = 1 hypotheses: E[ε₁x₀] = 0 and
E[ε₁x₁] = E[ε₁²] = σ². The Lean theorem assumes the full `Innovation` predicate (all t, all s < t) and integrability
for all t, s. So the blueprint statement is strictly weaker in its hypotheses than the Lean theorem, though the Lean
proof does use only t = 1. Either weaken the Lean hypotheses to the t = 1 facts, or have the blueprint say "Innovation (used at t = 1)".

**Docstring NIT:** the module header says ε_t is "uncorrelated with the past of x and E[ε_t x_t] = E[ε_t²] = σ²
(`Innovation`)". But `Innovation` does not contain E[ε_t²] = σ². That is the separate hypothesis `hεε`, and only at t = 1.

## ARSpectrum.lean

| Item | Verdict | Notes |
|---|---|---|
| `specOf` (def) | OK (NIT) | This is the real form of (1/2π)Σ_{h∈ℤ}γ(h)e^{−iωh} for even γ, with Hamilton's normalisation (1/2π). There is no sign issue because the form is real and even. NITs: (i) it reads only γ(h) for h ≥ 0, so for a non-even γ it silently symmetrises; (ii) `tsum` returns 0 when the tail is not summable, so `specOf` then equals γ(0)/2π (junk). The docstring says "with summable tail", but the definition does not enforce it. Neither point affects the theorems here, because AR(1) has a summable tail. |
| `specOf` vs `maSpec` | NIT | They are consistent but not linked. `maSpec` sums `maAutocov` over the range −q..q. `maAutocov σ² θ q h = σ² Σ_{j≤q} θ_j θ_{j+|h|}` vanishes for |h| > q only when θ_j = 0 for j > q. Under that hypothesis (the same one `maSpec_eq` needs), `specOf (maAutocov σ² θ q) = maSpec σ² θ q` by evenness and a finite tail. Without it the two can differ. The module docstring says honestly that the identification is not stated. A bridging lemma would be nice to have. |
| `one_sub_two_mul_cos_pos` | OK | D = 1 − 2a cos ω + a² ≥ (1 − |a|)² > 0. |
| `hasSum_pow_cos` | OK | Re 1/(1 − ae^{iω}) = (1 − a cos ω)/(1 − 2a cos ω + a²). Correct. |
| `tsum_pow_succ_cos` | OK | (1 − a cos)/D − 1 = (a cos − a²)/D. Correct. |
| `ar1_specOf` | OK | γ(h) = σ²a^{\|h\|}/(1 − a²) from `ar1_linAutocov` (ψ_j = a^j). Then s = σ²/(2π(1−a²)) · (D + 2a cos − 2a²)/D = σ²/(2πD), which matches Hamilton §6.1 (φ = a), with the correct sign on the 2φ cos ω term. |
| `ar1_specOf_pos` | OK | |
| `ar1_spec_witness` | OK (NIT) | Values checked: D = 5/4 − cos ω; s(0) = 1/(2π·¼) = 2/π; s(π) = 1/(2π·9/4) = 2/(9π). All correct, and they show low frequencies dominating for a > 0. NIT: the theorem is a pure computation on `linAutocov 1 (1/2)^j`. It never cites `ar1_causal_witness`, so the phrase "for the causal AR(1) with Rademacher noise" in its docstring and in the blueprint is backed only by reading the two theorems together (`ar1_causal_witness` proves that the Rademacher AR(1) has autocovariance `linAutocov 1 (1/2)^j`). The blueprint's `\uses{thm:ar1-causal-witness}` is not reflected in the Lean proof. A conjunct linking it (for example `Autocov … (linAutocov 1 …)`) would make it a genuine process-level witness. |

**Blueprint NIT (thm:ar1-spectrum):** `specOf` is a definition but is listed in a theorem's `\lean{}` rather than in its
own `\begin{definition}`. This is a cosmetic dependency-graph issue.

## Summary

- DEFECTs: none.
- NITs:
  1. The blueprint thm:innovation-quadratic lists only t = 1 hypotheses, while the Lean assumes the full `Innovation` and all-(t, s) integrability. The hypotheses are stronger than the proof needs but satisfiable.
  2. The module docstring attributes E[ε_t²] = σ² to `Innovation`. It is actually the separate hypothesis `hεε` at t = 1.
  3. `hσ` in `ar_causal_acf1_sq_lt` is redundant, because Lean evaluates 0/0 to 0.
  4. `specOf` has no summability or evenness guard, so on a non-summable γ it returns γ(0)/2π (junk).
  5. `specOf` is not proved equal to `maSpec` (equality holds when θ vanishes beyond q). This is acknowledged in the docstring.
  6. `ar1_spec_witness` is not tied to the Rademacher process inside Lean. Its link to `ar1_causal_witness` exists only in the docstring and blueprint.
  7. `specOf` should have its own blueprint definition.
