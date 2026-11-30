# Review record: large-game approximation with continuous costs (Macro/MFG/NPlayerCont.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Nothing WRONG. Frozen statements: Audit/Statements/MFGNPlayerCont.lean (frozen_mfgc_*, 2). Reverifiers: standard axioms, leanchecker exit 0, nanoda no typechecker errors.

Disposition: universe generalized to Type u; dummy game argument and own-state deviation class disclosed. The stale remark in MFG/NPlayer.lean (previous stacked batch) is superseded by the NPlayerCont header and left unedited to keep batches separate.

## Round 1

# Adversarial review: `Macro/MFG/NPlayerCont.lean` (statements only)

References: Huang–Malhamé–Caines (2006); Carmona–Delarue II (2018) ch. 6;
Gomes–Mohr–Souza (2010). Proofs are `sorry`, so they are not judged here.

## Verdict: no WRONG findings. Statements are faithful; 4 MINOR, rest OK.

## 1. `isEpsNash_eventually`: quantifier order — OK
`∃ N₀, ∀ (P : Type) [Fintype P] [DecidableEq P], N₀ ≤ card P → g.IsEpsNash (fun _ => α) ε`,
where `IsEpsNash pol ε := ∀ i β, β.Admissible → costN pol i ≤ costN (update pol i β) i + ε`.
So `N₀` is chosen before the player type `P`, before the player `i`, and before the
deviation `β`. It depends only on `g, α, m, ε` (and the hypotheses). This is the uniform
statement "ε_N → 0" written in ε–N₀ form, the HMC / Carmona–Delarue form. Fixing ε for all
`N ≥ N₀` with `ε` arbitrary is equivalent to `sup_i sup_β gain_N → 0`. `0 < ε` is needed
and is assumed.

Edge cases: `card P = 1` uses a junk `emp` over the empty set of others (the zero
vector, which is outside the simplex). This is harmless, because the existential lets the
prover pick `N₀ ≥ 2`, and the statement claims nothing about small `N`. When
`card P = 0`, `IsEpsNash` holds trivially. Neither case weakens the claim.

## 2. Universe restriction `P : Type` (and `Q : Type`) — MINOR
The statement quantifies only over player sets in `Type 0`. `IsEpsNash` depends on `P` only
up to equivalence, and every finite type is equivalent to `Fin n : Type`, so the
mathematical content is unchanged. Still, it is formally weaker than `Type u`, and the
transfer lemma is not stated. Optional fix: use `P : Type u` with a universe variable,
which is legal inside `∃ N₀, ∀ P`. The same applies to `Q : Type` in the auxiliary lemma.

## 3. Hypotheses: continuity on the simplex — OK
`ContinuousOn (g.F t) g.distSet` for `t < T` and `ContinuousOn g.G g.distSet`.
- On a finite state space, weak / W₁ / TV / Euclidean topologies on `P(X)` coincide, so this
  matches Carmona–Delarue's continuity in the measure argument. Continuity into
  `X → ℝ` (product topology) is equivalent to continuity of each `F t · x`.
- Continuity is required only on the simplex, which is the right domain: `emp` of `N−1 ≥ 1`
  others and `m t = flow α t` both lie in the simplex. Compactness gives the boundedness the
  proof needs. No bound or continuity on `L` is needed, because `L` enters only through the
  player's own row. This matches the reduction `costN_eq_costAgainst`.
- These hypotheses are *weaker* than the `Continuous (g.F t)` / `Continuous g.G` used by
  `exists_equilibrium`, so the theorem composes with existence. Continuity at `m t` plus
  boundedness would suffice. The hypothesis as stated is a reasonable strengthening and does
  not make the result vacuous.
- `F t` for `t ≥ T` is irrelevant to `costN`, so it is correctly left unconstrained.

## 4. Non-vacuity — OK
`IsEquilibrium` is satisfiable (`example₁_equilibrium`, where `F t m x = m x` is continuous
and `G = 0`; existence holds in general under `exists_equilibrium`). The conclusion is not
trivially true: `IsEpsNash` quantifies over all admissible deviations, and it fails for
`ε = 0` in general. The hypotheses are not contradictory.

## 5. `abs_iidMean_sub_le_of_continuousOn` — OK, one MINOR
`∃ C ≥ 0, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 0 < card Q → |E F(emp) x − F m x| ≤ η + C / card Q`.
- `C` is chosen before `Q`, so it is independent of the population. It depends only on
  `m, F, x, η`. This is the needed uniformity, and the docstring's "whatever the
  population" is accurate.
- The statement is true: take the `δ` from continuity at `m` and `B = sup |F · x|` on the
  simplex. Chebyshev with `iidMean_sqDist_le` gives `P(‖emp−m‖² ≥ δ²) ≤ 1/(nδ²)`, so
  `C = 2B/δ²`. `hm : IsDist m` puts `m` in the simplex. `0 < card Q` puts `emp z` in the
  simplex.
- MINOR: the argument `g : Game X` is a dummy. `distSet` ignores its game argument
  (`def distSet (_g : Game X) := {p | IsDist p}`), so `g` appears only to name the simplex.
  This is harmless but odd for a lemma that has no game in it. It is frozen as is.

## 6. Docstrings — MINOR (one stale claim elsewhere)
- The module and theorem docstrings in `NPlayerCont.lean` match the statements. They
  disclose the Markov own-state deviation class and say "No rate is claimed". There is no
  overclaim.
- MINOR (scope, disclosed): the deviation class is admissible randomized Markov policies of
  the player's own state. HMC and Carmona–Delarue allow deviations that use broader
  information (here, conditioning on the others' states could in principle help). This is
  stated in the docstrings and inherited from `IsEpsNash`.
- MINOR (stale text in `NPlayer.lean`, not edited): its Scope paragraph still says
  "Mere continuity would give `ε_N → 0` without a rate (not formalized)". `NPlayerCont`
  now formalizes exactly that. Update it to point to `isEpsNash_eventually`.

## 7. Frozen.lean consistency — OK
`frozen_mfgc_abs_iidMean_sub_le_of_continuousOn` and `frozen_mfgc_isEpsNash_eventually`
match the library statements token for token: binders, hypotheses, quantifier order,
`Q`/`P : Type`, and the conclusions. Each is closed by direct application. The section
variable `{Q : Type*}` in the library is shadowed by the bound `Q` and is not included, so
there is no hidden extra argument.

## Round 2

# Adversarial review, round 2: `Macro/MFG/NPlayerCont.lean` (statements only)

References: Huang–Malhamé–Caines (2006); Carmona–Delarue II (2018) ch. 6;
Gomes–Mohr–Souza (2010). Proofs are `sorry` and are not judged. I formed this view
before reading REVIEW-round1.md.

## Verdict: no WRONG findings. 2 MINOR items remain, both disclosed. Everything else is OK.

## Independent findings

### A. `isEpsNash_eventually` — OK
- Quantifier order: `∃ N₀, ∀ (P : Type u) [Fintype P] [DecidableEq P], N₀ ≤ card P → IsEpsNash`.
  `IsEpsNash` quantifies over `i` and the admissible `β` inside, so `N₀` depends only on
  `g, α, m, ε`. It is uniform in the player and the deviation. This is the ε–N₀ form of
  `sup_i sup_β gain_N → 0` (HMC; Carmona–Delarue Thm 6.7 style, without a rate).
- Truth: player `i` starts from `m₀`, as the population does. `costN_eq_costAgainst`
  shows that the deviator's cost is a single-agent cost against `E F(emp_{-i})`.
  `IsEquilibrium.optimal` is optimality at the population level against `m`, and that is
  the same single-agent cost from `m₀`. So population-level optimality is enough, and
  the weaker equilibrium notion from `Existence` (rows off the path are unrestricted)
  does not break the claim. Uniform closeness then comes from
  `abs_costAgainst_sub_le` plus the lemma below, applied to finitely many `(t, x)`.
- Hypotheses: `ContinuousOn (g.F t) distSet` for `t < T`, and `ContinuousOn g.G distSet`.
  On a finite `X` every standard topology on `P(X)` coincides, so this is the canonical
  continuity in the measure. Asking for continuity only on the simplex is the right domain,
  because `emp` of at least one other player and `flow α t` lie there. It is weaker than
  the `Continuous` used by `exists_equilibrium`, so the two results compose. There is no
  hypothesis on `L`, which is correct because `L` enters only through the player's own row.
- Edge cases: when `N = 1`, `emp` over an empty set is the zero vector (junk). That case
  is avoided by choosing `N₀ ≥ 2`, and the existential allows that choice. When `N = 0`
  the statement holds vacuously. Neither case weakens the claim.
- Non-vacuity: the hypotheses are satisfiable (`example₁_equilibrium`, where `F` is the
  identity in `m` and `G = 0`), and the conclusion is not trivial.

### B. `abs_iidMean_sub_le_of_continuousOn` — OK
`∃ C ≥ 0, ∀ (Q : Type u) …, 0 < card Q → |E F(emp) x − F m x| ≤ η + C / card Q`.
`C` comes before `Q`, so the bound is uniform over populations. The statement is true:
take `δ` from continuity at `m`, let `B` be the bound of `F · x` on the compact simplex,
and apply Chebyshev with `iidMean_sqDist_le`. That gives `C = 2B/δ²`. `hm` puts `m` in
the simplex. The section variable `{Q : Type*}` is shadowed by the bound `Q` and does not
enter the statement.

### C. Docstrings — OK
The module and theorem docstrings match the statements. They say "No rate is claimed",
they disclose the own-state Markov deviation class, and they note that `g` only names
`distSet`. There is no overclaim.

### D. Frozen.lean — OK
Both frozen statements match the library token for token: the binders and their order,
`(x : X)` explicit, `Q`/`P : Type u` with `universe u`, the hypotheses, and the
conclusions. Each is closed by direct application with the matching explicit arguments
(`g hm x hF hη`; `g.… h hF hG hε`).

## Status of round-1 MINOR points

1. **Universe `P : Type` / `Q : Type`.** FIXED. Both the library and Frozen now use
   `Type u` with a declared `universe u`.
2. **Dummy `g : Game X` in the auxiliary lemma.** NOT CHANGED, but DISCLOSED. The module
   docstring now says that the game argument only names `distSet`. It stays a MINOR
   cosmetic item and is acceptable because it is frozen.
3. **Deviation class limited to own-state Markov policies.** DISCLOSED, as before, in both
   the `NPlayerCont` docstrings and `IsEpsNash`. It stays a MINOR scope limitation relative
   to HMC and Carmona–Delarue.
4. **Stale "continuity not formalized" remark in `NPlayer.lean`.** PARTLY ADDRESSED. The
   `NPlayerCont` module docstring now says it "supersedes the remark in `MFG/NPlayer`", but
   the remark itself is still in `NPlayer.lean` ("Mere continuity would give `ε_N → 0`
   without a rate (not formalized)"). It is disclosed, so it remains MINOR. Suggested fix:
   change that sentence to point to `NPlayerCont.isEpsNash_eventually`.

## Summary table

| Item | Class |
|---|---|
| `isEpsNash_eventually`: statement, quantifiers, hypotheses | OK |
| `abs_iidMean_sub_le_of_continuousOn` | OK |
| Docstrings in `NPlayerCont` | OK |
| Frozen.lean match | OK |
| Universe generality | OK (fixed) |
| Dummy `g` argument | MINOR (disclosed) |
| Own-state Markov deviations only | MINOR (disclosed scope) |
| Stale remark in `NPlayer.lean` | MINOR (disclosed in `NPlayerCont`, not fixed at the source) |
