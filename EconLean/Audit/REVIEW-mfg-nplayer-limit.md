# Review: limits of N-player equilibria (Macro/MFG/NPlayerLimit)

Disposition: two context-isolated adversarial rounds; no statement WRONG. Round 1: citation fixes (Lacker 2016 is open-loop; closed-loop is Lacker 2020 with DGG 2016 counterexample; GMS 2010 is the model, DGG 2019 the forward direction), 'converge' overclaim changed to 'every limit point', added isEquilibrium_of_tendsto_of_admissible (frozen), documented the continuity/lsc weakening as not formalized, updated the stale scope note in Macro/MFG/NPlayer. Round 2: all resolved; applied nits (citation wording, grammar, rewrapped a docstring line starting with 'theorem' that confused the proof stripper).

Reverifiers: #print axioms standard only (7 frozen); leanchecker exit 0; nanoda clean (16633 decls).

## Round 1
# Review: Macro/MFG/NPlayerLimit.lean (statements only; proofs stripped)

Reviewer: context-isolated adversarial review. Inputs: out/NPlayerLimit.lean, out/Frozen.lean, out/support/*.

## Frozen-file check
All six frozen statements (`cost_le_of_isEpsNash`, `admissible_of_tendsto`,
`isEquilibrium_of_tendsto_all`, `isEquilibrium_of_tendsto`,
`exists_isEquilibrium_of_isEpsNash`, `trunc_of_lt`) match the module verbatim
(binders, hypotheses, conclusions, `omit` clauses). The `tendsto_*` helpers, the `*_congr` lemmas
and `trunc_admissible` are not frozen; that is acceptable because they are helpers.

## Verdicts

| Theorem | Verdict |
|---|---|
| `cost_le_of_isEpsNash` | OK |
| `admissible_of_tendsto` | OK |
| `tendsto_flow` | OK |
| `tendsto_of_lipschitz` | OK |
| `tendsto_costAgainst` | OK |
| `trunc` / `trunc_of_lt` / `trunc_admissible` | OK |
| `flow_congr`, `cost_congr`, `cost_congr_env` | OK |
| `isEquilibrium_of_tendsto_all` | OK (MINOR: stronger hypotheses than needed) |
| `isEquilibrium_of_tendsto` | OK (MINOR: same) |
| `exists_isEquilibrium_of_isEpsNash` | OK |
| Module docstring (citations / scope) | MINOR, with two factual errors in citations |

No statement is WRONG. All of them are true and non-vacuous. The hypotheses can be met:
take an MFE `α` (from `MFG/Existence`), `α n := α`, `|P n| = n + 2`, and `ε n` equal to the
forward bound from `isEpsNash_of_isEquilibrium`.

## Q1. Is the N-player object right for a converse?
Yes. Each restriction weakens the hypothesis, which makes the converse stronger:
- **Deviations limited to own-state Markov policies.** `IsEpsNash` checks fewer deviations
  than full-information Nash, so it is a weaker premise. A theorem that concludes MFE from
  this premise covers every stronger notion. Against independent others who use own-state
  Markov policies, the deviator faces Markov expected costs `E F(emp_{-i})`. Her own path
  history therefore gains her nothing, so Markov deviations lose nothing on that axis.
- **Symmetric profiles.** This is a real restriction on the premise. It is also the reason
  the limit is a *pure, deterministic-flow* MFE. Players are independent (`profLaw` is a
  product) and share one policy, so the LLN makes `emp_{-i}` concentrate on `flow α n`.
  This matches the literature: limits of symmetric, distributed (own-state) equilibria
  without common noise are strong MFE. The weak/randomized limits appear only for
  asymmetric or full-information profiles.

## Q2. Hypotheses of `isEquilibrium_of_tendsto`
They are reasonable, and none is vacuous:
- `|P n| → ∞` and `ε n → 0`: these are the standard assumptions. When `|P n| ≤ 1`, `costN`
  evaluates `F` at the junk `emp` of an empty type. This is harmless because only
  eventual terms matter.
- Pointwise convergence at `t < T`: this is the right requirement, because nothing at
  `t ≥ T` enters any cost (`cost_congr`). The space is finite-dimensional, so pointwise
  convergence is the same as uniform convergence. For this reason `exists_…` can always
  supply such a sequence.
- `hL` (continuity of `L t x` on the simplex): needed for
  `cost (trunc a) ≤ liminf cost (α n)`. The deviation `β` is fixed, so only the
  equilibrium side needs it. **Lower semicontinuity would suffice.** (Fix, optional:
  weaken to `LowerSemicontinuousOn`, or note this in the docstring.)
- `K`-Lipschitz `F`, `G`: this is stronger than needed. The limit theorem needs only the
  error to vanish, so continuity on the simplex is enough, via
  `abs_iidMean_sub_le_of_continuousOn` from `NPlayerCont`. The Lipschitz constant matters
  only for the finite-`N` rate in `cost_le_of_isEpsNash`. (Fix, optional: add
  `isEquilibrium_of_tendsto_cont` with `ContinuousOn (g.F t) g.distSet` and
  `ContinuousOn g.G g.distSet`, or state in the Scope section that Lipschitz is used only
  for convenience.) `hK : 0 ≤ K` is harmless.

## Q3. The conclusion with `trunc a`
It is honest. `Policy.Admissible` requires probability rows at **every** date. A limit
taken only at `t < T` leaves `a t` for `t ≥ T` unconstrained and possibly non-stochastic,
so `IsEquilibrium a _` could not hold as stated. `trunc` repairs only those dates, and
those dates are cost-irrelevant: `IsEquilibrium.consistent` checks `t ≤ T`, and
`flow (trunc a) t = flow a t` for `t ≤ T`. The conclusion does not hide any dates where
the policy matters.
- MINOR fix (convenience): add the corollary
  `(ha : a.Admissible) → g.IsEquilibrium a (g.flow a)` under the `t < T` limit
  hypothesis. It follows from the theorem together with `cost_congr` and `flow_congr`.
- `exists_isEquilibrium_of_isEpsNash` is honest. The witness `a` is tied to the sequence
  only on dates `t < T`; it is the truncated limit. The docstring says exactly this ("the
  (truncated) limit"; "restriction to dates t < T is a limit point"). The statement is
  not trivial, because `a` must be a limit point *and* an equilibrium at the same time.
  Compactness holds because there are finitely many coordinates, all in [0,1].

## Q4. `cost_le_of_isEpsNash`
This is correctly stated as an approximate-MFE property. Consistency is exact
(`m = flow α`). Optimality holds up to `ε + 2(T+1)K/√(N-1)` against every admissible `β`.
The derivation is sound:
1. `costN_eq_costAgainst` reduces both sides to `costAgainst · Ẽ`.
2. Apply `IsEpsNash` with one player.
3. Use `abs_costAgainst_sub_le` twice, each step costing `(T+1)K/√(N-1)`.

The optimality is population-level, aggregated over `m₀`, the same as `IsEquilibrium`.
That is consistent with how `costN` aggregates over the initial law.

## Q5. Scope and citation discussion. Needs correction (MINOR)
1. **"Lacker's characterization covers asymmetric and closed-loop equilibria" is
   inaccurate.** Lacker 2016 (PTRF) treats *open-loop* approximate equilibria, which may
   be asymmetric and use full information. Its limits are weak MFE, and it proves the
   converse too: every weak MFE is such a limit. Closed-loop (full-state Markov)
   equilibria are treated in Lacker, "On the convergence of closed-loop Nash equilibria to
   the mean field game limit", AAP 30 (2020). That paper needs non-degenerate noise.
   Without such noise, closed-loop limits can fail to be MFE at all. Doncel–Gast–Gaujal,
   "Are mean-field games the limits of finite stochastic games?" (2016) gives a
   finite-state counterexample.
   *Fix:* "Lacker (2016) covers asymmetric open-loop equilibria, whose limits are weak
   (randomized) MFE; closed-loop equilibria (Lacker 2020, AAP) need further conditions
   and can fail to converge to an MFE in finite-state models (Doncel–Gast–Gaujal 2016).
   Neither is formalized."
2. **The finite-state citations are mis-assigned.** Gomes–Mohr–Souza 2010 (JMPA,
   discrete time) is the *model* source. It proves existence, uniqueness, and convergence
   to stationary solutions, and to my knowledge it contains no N-player convergence. The
   N+1-player convergence result is in Gomes–Mohr–Souza, "Continuous time finite state
   mean field games", AMO 68 (2013). Doncel–Gast–Gaujal 2019 (Dyn. Games Appl.) proves
   existence and the *forward* direction (MFE ⇒ ε-Nash); it does not prove this converse.
   *Fix:* cite GMS 2010 and DGG 2019 as the source of the model and of the forward
   direction, not as sources for the converse.
3. Fischer 2017 (AAP) and Carmona–Delarue vol. II ch. 6 are appropriate citations. Both
   treat limits of N-player equilibria, with weak limits in general.
4. **Wording in the module opening:** "symmetric approximate Nash equilibria …
   *converge* to mean field equilibria" overclaims. Only subsequential limits exist, and
   they are MFE; the full sequence need not converge, and MFE need not be unique.
   *Fix:* "every limit point of … is a mean field equilibrium (and limit points exist)".
5. Stale text outside the module: the Scope section of `NPlayer.lean` still says "the
   converse direction … is not formalized". *Fix:* update it to point at `NPlayerLimit`.
   This file was not edited, per instructions.

## Round 2
# Review round 2: Macro/MFG/NPlayerLimit.lean (statements only)

Inputs: out2/NPlayerLimit.lean, out2/Frozen.lean, out2/blueprint-mfg-limit.tex,
out2/NPlayer-scope-excerpt.txt, out2/support/*, REVIEW-round1.md.

## Frozen-file check
There are 7 frozen statements, including the new `isEquilibrium_of_tendsto_of_admissible`.
A script compared each signature (the text from `theorem <name>` up to `:=`) after trimming
whitespace. All 7 match the module verbatim. The `omit [DecidableEq X]` on
`admissible_of_tendsto` is present in both files.

## Verdicts

| Theorem | Verdict |
|---|---|
| `cost_le_of_isEpsNash` | OK |
| `admissible_of_tendsto` | OK |
| `tendsto_flow`, `tendsto_of_lipschitz`, `tendsto_costAgainst` | OK |
| `trunc`, `trunc_of_lt`, `trunc_admissible` | OK |
| `flow_congr`, `cost_congr`, `cost_congr_env` | OK |
| `isEquilibrium_of_tendsto_all` | OK (stronger hypotheses than needed; documented) |
| `isEquilibrium_of_tendsto` | OK (same) |
| `isEquilibrium_of_tendsto_of_admissible` (new) | OK |
| `exists_isEquilibrium_of_isEpsNash` | OK |
| Module docstring and blueprint | MINOR (nits only, see below) |

New theorem: `ha : a.Admissible` constrains only the dates `t >= T`, because the limit
already forces `IsDist (a t x)` for `t < T`. The conclusion follows from
`isEquilibrium_of_tendsto` together with `trunc_of_lt`, `flow_congr`, `cost_congr` and
`cost_congr_env`. It is true and non-vacuous: take a constant sequence at an MFE. It is
also the natural "the limit itself is an MFE" form. No statement is WRONG, and no
hypothesis is vacuous or unsatisfiable.

## Status of round-1 findings
1. Q3 corollary for an admissible limit: **RESOLVED**. `isEquilibrium_of_tendsto_of_admissible`
   was added, frozen, and listed in the blueprint.
2. Q2 hypotheses stronger than needed (lsc `L`, continuous `F`/`G`): **RESOLVED by
   documentation**. The Scope section now says Lipschitz is used only through continuity
   plus the finite-`N` bound, and that the continuity/lsc version is not formalized.
   That is acceptable.
3. Q5.1 "Lacker covers asymmetric and closed-loop": **RESOLVED**. The text now reads
   "Lacker 2016 for open-loop (weak limits); Lacker 2020 AAP for closed-loop; DGG 2016
   counterexample". This is accurate.
4. Q5.2 misassigned finite-state citations: **RESOLVED**. GMS 2010 and DGG 2019 are now
   cited for the model and the forward direction, not for the converse. Nit:
   "the model and the forward direction follow GMS 2010 and DGG 2019" could be read as
   saying GMS 2010 proves the forward direction. GMS 2010 is the model source; the
   N-player forward result is DGG 2019. Optional fix: "model: GMS 2010; forward
   direction: DGG 2019".
5. Q5.4 "converge" overclaim: **RESOLVED**. The module and blueprint now say "every limit
   point ... is a mean field equilibrium".
6. Q5.5 stale Scope text in NPlayer.lean: **RESOLVED**. The excerpt now points to
   `Macro/MFG/NPlayerLimit`.

## New issues
- **N1 (MINOR, tooling hazard).** In the source (src/NPlayerLimit.lean:44), a line inside
  the module docstring begins with the word `theorem`: "theorem uses only through
  continuity plus the finite-`N` bound; a version". Lean ignores it. Line-based tooling
  does not: the proof stripper treated it as a declaration, and out2/NPlayerLimit.lean
  now carries a spurious `:= by sorry` inside the Scope paragraph. Any `^theorem` grep or
  frozen-sync script would be fooled the same way. *Fix:* rewrap the paragraph so that
  no comment line starts with `theorem`, `lemma` or `def`.
- **N2 (nit, grammar).** "If all players using `α` is an `ε`-Nash equilibrium" appears
  in the `cost_le_of_isEpsNash` and `isEquilibrium_of_tendsto` docstrings and in the
  blueprint. Suggest "If the profile in which every player uses `α` is ...".
- **N3 (nit).** The blueprint corollary says "its limit (continued after T) is a mean
  field equilibrium". The Lean statement gives an `a` that is itself an MFE and agrees
  with the subsequential limit at `t < T`. These are consistent; no change needed.

Overall: all round-1 findings are resolved, either in code or in documentation. The
statements are correct and faithful to the literature for the symmetric,
decentralized-information, finite-state setting.
