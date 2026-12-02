# Independent statement review: `TimeSeries/YuleWalkerConsistency.lean`

Scope: statements only (proofs compile; not re-checked). References: Brockwell & Davis (1991) §7.2, §8.1–8.2; Hamilton (1994) §5.7, §7.2.
Files: `EconLean/Econometrics/TimeSeries/YuleWalkerConsistency.lean`, dependencies in `YuleWalker.lean`, `WhiteNoise.lean`,
`LinearProcessAutocov.lean`, `Autocorrelation.lean`, `Asymptotics/Extremum.lean`; blueprint `econometrics5.tex` §"Consistency of the Yule–Walker estimator".

**Verdict:** No statement-level DEFECT in the Lean file. The main theorem is a correct, non-vacuous continuous-mapping-theorem
result. Its key probabilistic input, consistency of the sample autocovariances, is stated as a hypothesis and the module docstring
says so plainly. The white-noise witness is genuine: it is tied to an actual process, uses the actual `sampleAutocov`, and proves
`E[γ̂ₙ(1)²] = 1/n` and Chebyshev. But it only covers the degenerate case `a = 0`, where `γ̂ₙ(0) ≡ 1`. One DEFECT is in the blueprint
`\uses` graph. Everything else is a NIT.

## Statement-by-statement

| Item | Lean statement | Assessment |
|---|---|---|
| `tendstoInMeasure_pi` | coordinatewise →p ⇒ joint →p, finite index set, sup metric | Correct and standard. |
| `ywEst m g` | `(toeplitz g)⁻¹ *ᵥ (g 1, …, g (m+1))` | Matches B&D (8.1.3) `φ̂ = Γ̂_p⁻¹ γ̂_p` with p = m+1. `⁻¹` is Mathlib's junk inverse (0 for singular), which is harmless because the limit Γ is invertible. |
| `yule_walker_consistent` | `IsUnit det Γ` and `∀ h, abs h ≤ m+1 → γ̂ₙ(h) →p γ(h)` ⇒ `ywEst m γ̂ₙ →p ywEst m γ` | The mode is correct (`TendstoInMeasure` is convergence in probability, as in Hamilton §7.2). The quantifier "for each fixed lag" is correct. The hypotheses are satisfiable (for example γ̂ₙ ≡ γ with Γ = I), so they are not vacuous. The limit is `Γ⁻¹γ`, not φ, and the docstring says so honestly. |
| `ar1_yw_consistent` | `σ2 ≠ 0`, `abs a < 1`, γ̂ₙ(0), γ̂ₙ(1) →p AR(1) γ(0), γ(1) ⇒ γ̂ₙ(1)/γ̂ₙ(0) →p a | Correct: this is the CMT with (x,y) ↦ y/x. γhat is arbitrary and the consistency inputs are hypotheses. |
| `sampleAutocov` | `(1/n) Σ_{t<n} x_t x_{t+h}`, h : ℕ | Non-textbook form, partly disclosed (see N3). |
| `integral_rad_mul_eq_zero`, `integral_rad_four` | lone coordinate ⇒ mean 0; `E[r_s r_{s+1} r_t r_{t+1}] = [s=t]` | Correct and verified numerically (below). |
| `rad_sampleAutocov_zero` | γ̂ₙ(0) = 1 pointwise for n ≥ 1 | Correct (r_t² = 1). |
| `rad_sampleAutocov_one` | `E[γ̂ₙ(1)²] = 1/n` for n ≥ 1, and γ̂ₙ(1) →p 0 | Correct and verified numerically. This is a real proof for actual data, not an assumption. |
| `rad_yw_witness` | IsAR(p=0, φ=0) ∧ Autocov = linAutocov 1 0ʲ ∧ both consistency hypotheses ∧ ratio →p 0 | Genuine and tied to the process `x_t = r_t` on `coins ℤ`. `0^0 = 1` gives γ = 1[h=0], which is correct. Its limits are degenerate (see N1). |

## Findings

### DEFECT

**D1 (blueprint `\uses` graph is wrong).** All `\uses` labels exist (checked across `chapters/*.tex`):
`lem:tendsto-in-measure-pi`, `thm:acf-ar1-arma11`, `thm:ar1-yule-walker-witness`, `thm:ar1-yw-consistent`, `thm:rad-sample-autocov`
are in econometrics5.tex, `def:yule-walker` is in econometrics6.tex, and `thm:toeplitz-pd` is in econometrics7.tex. But the
dependencies are misdescribed:
- `thm:rad-sample-autocov` has `\uses{thm:ar1-yule-walker-witness}`. That label is the unrelated φ = 1/2 AR(1) witness
  (`ar1_yule_walker_witness`, l. 530), and nothing in the Rademacher sample-autocovariance results uses it. The real dependency,
  `def:white-noise` (econometrics7.tex: `coins`, `rad`, `rad_mul_self`, `integral_rad`, `integral_rad_mul`), is missing.
- `thm:yw-consistent` and `thm:ar1-yw-consistent` both rely on the CMT and on `tendstoInMeasure_prodMk` / `continuousAt_inv_of`
  (label `lem:conv-tools`, econometrics3.tex), but neither lists it.
- `thm:rad-yw-witness` omits `def:yule-walker` (IsAR, Autocov), `thm:ar1-arma11-autocov` (`ar1_linAutocov`) and `def:white-noise`
  (`integral_rad_mul`).
- `thm:yw-consistent` lists `def:yule-walker` and `thm:toeplitz-pd`, but the Lean statement uses only `toeplitz`. `toeplitz-pd` is
  only referenced in prose, which is acceptable but loose.

These errors are low severity because no math is wrong. They are still a misdescription of the formal dependency graph.

### NIT

**N1 (the witness is real but degenerate).** For white noise, `γ̂ₙ(0) ≡ 1` deterministically, so the Yule–Walker ratio *equals*
γ̂ₙ(1), and the only probabilistic content is a 1-dependent Chebyshev bound for `Σ r_t r_{t+1}`. Nothing proves the hypothesis
`hcons` for any process with real serial dependence (AR(1) with a ≠ 0, which needs an ergodic or mixing WLLN for `x_t x_{t+h}`),
or for the general-m theorem. The module docstring ("For a concrete process it is proved here") and the blueprint are accurate
about this, but a reader could overread "consistency of Yule–Walker" as proved for AR data. It is proved only *conditionally* for
AR data, and unconditionally only for a = 0.

**N2 (`yule_walker_consistent` itself is never instantiated).** The witness goes through `ar1_yw_consistent`, which is proved
directly by the CMT and not as the m = 0 case of `yule_walker_consistent` (definitionally `ywEst 0 g = (g 0)⁻¹ · g 1`). The general
theorem's hypotheses are trivially satisfiable, so it is not vacuous. But no instance connects it to `sampleAutocov` (which takes
h : ℕ, so it would need `h.natAbs`, as the witness does for the AR(1) case).

**N3 (sample autocovariance differs from B&D (7.2.1), and only partly disclosed).** The textbook form is
`γ̂(h) = n⁻¹ Σ_{t=1}^{n−h} (x_{t+h} − x̄)(x_t − x̄)`. The Lean version differs in three ways:
- (a) it is uncentred (disclosed: "(uncentred)"). That is fine for a known-zero-mean process, but it is not the textbook estimator
  when the mean is unknown;
- (b) it uses observations `x_0 … x_{n−1+h}` (n + h data points, always n summands), not n observations with n − h summands. This
  is **not disclosed**. It is asymptotically equivalent for fixed h, but it is a different estimator. With the textbook truncation,
  Γ̂ is guaranteed nonnegative definite (B&D §7.2), and this version gives no such guarantee;
- (c) it is defined only for h ≥ 0.

Divisor 1/n agrees with B&D. Since the general theorems take an arbitrary `γhat`, none of this affects them, only the witness.
Numerically (AR(1), a = 0.5, Gaussian), the Lean ratio and the centred B&D ratio both converge to 0.5 (mean abs error 0.0097 vs
0.0097 at n = 5000).

**N4 (citation).** The docstring says that "B&D Theorem 8.1.1: φ̂ = Γ̂⁻¹γ̂ → φ given consistent sample autocovariances". B&D
Thm 8.1.1 is actually the asymptotic *normality* of Yule–Walker for causal AR(p) with iid noise
(√n(φ̂ − φ) ⇒ N(0, σ²Γ_p⁻¹), σ̂² →p σ²). Consistency is a corollary, and B&D derive the sample-ACVF consistency rather than
assuming it. The Lean result is the CMT step only (Hamilton §7.2 style). Suggested wording: "the continuous-mapping step of
B&D Thm 8.1.1".

**N5.** `ar1_yw_consistent` assumes `σ2 ≠ 0` rather than `σ2 > 0`. The result stays true for a negative "variance" because only
γ(0) ≠ 0 is needed, but it is not tied to any process (it takes no `Autocov` hypothesis). The γ in the hypotheses is the formula
`linAutocov σ2 aʲ`, not a process's autocovariance. This is acceptable for a CMT lemma.

**N6.** The blueprint for `thm:yw-consistent` says "for an AR process with nondegenerate innovations, Γ is positive definite and the
limit is the AR coefficient vector". This is prose resting on `toeplitz_posDef` / `yule_walker_unique` (which exist, in
`YuleWalkerPD.lean`). No Lean corollary states `φ̂ₙ →p φ` directly. That would be easy to add and would make the headline claim formal.

**N7.** `rad_yw_witness` checks `IsAR` and `Autocov` but not `Innovation` (needed for φ = Γ⁻¹γ identification in general). For
a = 0 this does not matter.

## Numerical verification (numpy; script at scratchpad `yw.py`)

- Exact enumeration over all sign vectors gives `E[γ̂ₙ(1)²] = 1/n` exactly for n = 1..8 (1, 0.5, 0.3333, 0.25, 0.2, 0.1667,
  0.1429, 0.125). Monte Carlo (4×10⁵ reps) gives n = 10: 0.10013, n = 50: 0.02004, n = 200: 0.005002. ✓
- γ̂ₙ(0) = 1 for every simulated path. ✓
- Exact enumeration of `E[r_s r_{s+1} r_t r_{t+1}]` for s, t ∈ {0..5}: all 36 values equal `[s = t]`. ✓
- Chebyshev bound P(abs γ̂ₙ(1) ≥ 0.1) ≤ 1/(nε²): empirical 0.367 ≤ 1.0 (n = 100), 0.002 ≤ 0.1 (n = 1000). ✓

## Summary

- **Honesty of the probabilistic input:** good. `hcons`, `h0` and `h1` are explicit hypotheses, and the module docstring has a
  bolded "The probabilistic input is a hypothesis."
- **Witness:** a real proof for actual Rademacher data (second moment and Chebyshev, not assumed), but only for the trivial AR
  coefficient a = 0.
- **Defects:** 1 (blueprint `\uses` graph).
- **Nits:** 7.
