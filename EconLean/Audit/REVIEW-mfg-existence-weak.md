# Review record: MFG existence under weakened continuity (Macro/MFG/ExistenceWeak.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Nothing WRONG. Frozen statements: Audit/Statements/MFGExistenceWeak.lean (frozen_mfgw_*, 4). Reverifiers: standard axioms, leanchecker exit 0, nanoda no typechecker errors.

Disposition: round-1 MINOR points (direction of transfer, side conditions, 'minimal' wording) fixed; round-2 wording points fixed. Existence.lean is not edited (it belongs to an earlier stacked batch).

## Round 1

# Adversarial review: `Macro/MFG/ExistenceWeak.lean`

Scope: statements, definitions, docstrings (proofs are `sorry` and not judged).
References: Gomes–Mohr–Souza (2010), discrete-time finite-state MFG; Lasry–Lions (2007).

## Verdict

No WRONG findings. The weakened hypotheses are genuinely weaker, still sufficient,
the regularization is faithful, and the headline theorems are non-vacuous.
Three MINOR docstring issues.

## 1. Are the hypotheses genuinely weaker? — OK

| Old (`Existence`, `Bellman`) | New (`ExistenceWeak`) |
|---|---|
| `∀ t x, ContinuousOn (L t x) distSet` | `∀ t < T, ∀ x, …` |
| `∀ t x, ConvexOn ℝ distSet (L t x)` | `∀ t < T, ∀ x, …` |
| `∀ t, Continuous (F t)` | `∀ t < T, ContinuousOn (F t) distSet` |
| `Continuous G` | `ContinuousOn G distSet` |

Each new hypothesis is implied by the old one (`Continuous.continuousOn`,
restriction of `∀ t`). Strictly weaker: e.g. `F t m x = 1/(m x)` off the simplex
interior, or any `L t x` with `t ≥ T` that is discontinuous, satisfy the new and
not the old. The monotonicity hypotheses (`hFm`, `hGm`) are unchanged.

## 2. Are they still sufficient in the canonical theory? — OK

The game only reads `L t`, `F t` for `t < T` (`controlCost`, `envCost` sum over
`range T`; `J`, `V` branch on `t < T`) and only evaluates `F t`, `G` at
`m t`, which in an equilibrium is a flow of an admissible policy, hence a
probability vector. With continuity on the compact simplex and convexity of
`L t x` in the transition vector, the occupation-measure/Kakutani argument goes
through (standard; GMS 2010, Cardaliaguet's relaxed formulation).

## 3. Faithfulness of `regularize` — OK

* `regularize` keeps `T`, `m₀`, `m₀_dist`; so `flow_regularize` (unconditional) is correct.
* `L` is cut off to `0` for `t ≥ T`, values never read by `cost`/`J`/`V`.
* `extF t` is the Tietze extension when `t < T` and `F t` is continuous on the
  simplex, else `0`; `extG` likewise. Both branches are continuous, so
  `continuous_extF`/`continuous_extG` being unconditional is correct. The `0`
  junk branch only arises when the hypotheses fail or at `t ≥ T` (unused); the
  equality lemmas `extF_eq`, `extG_eq`, `cost_regularize`, `J_regularize`
  correctly carry the hypotheses and the in-simplex side condition
  `∀ t ≤ T, m t ∈ distSet`.
* `distSet` ignores its game argument, so `g.regularize.distSet = g.distSet`
  definitionally (also pinned by `frozen_mfgw_distSet_eq`).
* `exists_continuous_extension`: the simplex is closed in the finite-dimensional
  normed space `X → ℝ`, and the codomain `X → ℝ` is a finite product of `ℝ`; the
  coordinatewise Tietze extension exists. True.

**Equilibrium preservation.** `isEquilibrium_of_regularize`: if `(α, m)` is an
equilibrium of `g.regularize`, then `m t = flow α t` is a distribution for
`t ≤ T` (`flow_isDist`), so `cost_regularize` applies to every admissible `β`
and optimality transfers. Statement true and enough for existence.

**Bellman preservation.** `IsBellmanOptimal` compares `J` over admissible policies
at `t ≤ T`; `J_regularize` gives equality for all `t x` (for `t ≥ T`, `J = G(m T)`
with `m T` in the simplex). So Bellman optimality transfers. OK.

**Uniqueness.** `exists_unique_path_of_simplex` quantifies uniqueness over
equilibria of the *original* `g` (not of `g.regularize`), and `StrictMonotone'`
is a statement on distributions only, so `lasryLions_common_path` applies
directly to `g`. Correct and faithful.

## 4. Vacuity / junk values — OK

Hypotheses are jointly satisfiable (`example₁`: `L = 0`, `F t m x = m x`, `G = 0`).
`ConvexOn ℝ distSet _` requires `Convex ℝ distSet`, which holds (`convex_distSet`).
`Nonempty X` follows from `m₀_dist`. Equilibrium paths are constrained only on
`t ≤ T`, which is exactly what the game reads; uniqueness is stated on `t ≤ T`.
No junk-value leakage into the headline statements.

## 5. Frozen statements — OK

The three `frozen_mfgw_*` theorems match the library statements verbatim (the
library's `variable {g}` matches the frozen `{g : Game X}` binder);
`frozen_mfgw_distSet_eq` additionally pins the meaning of `distSet`.

## 6. Docstrings

* **MINOR** — Module docstring: "So its equilibria, and its Bellman-optimal
  equilibria, are those of the original game." The claimed equivalence is true
  (the converse also holds, since any equilibrium path of `g` lies in the
  simplex), but only the direction regularize ⇒ original is stated in the file
  (`isEquilibrium_of_regularize`; the Bellman direction is not stated as a lemma
  at all). Suggest "are equilibria (resp. Bellman-optimal equilibria) of the
  original game" or add the converse.
* **MINOR** — Module docstring: "the same population costs against any
  distribution path, and the same individual costs-to-go": true only under
  `hF`, `hG` and for paths in the simplex at `t ≤ T` (as the lemmas say). Since
  "distribution path" can be read as "path in the simplex", this is fine but
  the dependency on `hF`/`hG` (otherwise `extF = 0`) is not mentioned.
* **MINOR** — "under minimal hypotheses" / title "under minimal continuity":
  "minimal" means "no stronger than what the game reads", not "necessary".
  Convexity of `L t x` is a sufficient, not a necessary, condition, and
  continuity is not necessary either. Suggest "weakened" or a one-line gloss.
* OK — `regularize` docstring, `exists_continuous_extension`, `cost_regularize`,
  `J_regularize`, `isEquilibrium_of_regularize`, and the three headline
  docstrings match their statements.

## Round 2

# Adversarial review, round 2: `Macro/MFG/ExistenceWeak.lean`

Scope: statements, definitions, docstrings (proofs are `sorry`, not judged).
References: Gomes–Mohr–Souza (2010); Lasry–Lions (2007).
Independent view formed first; round-1 review consulted afterwards.

## Verdict

No WRONG findings. All three round-1 MINOR points are addressed. Two small
residual MINOR items (wording only), neither affecting any statement.

## 1. Headline statements — OK

* `exists_equilibrium_of_simplex`, `exists_bellman_equilibrium_of_simplex`,
  `exists_unique_path_of_simplex` take `L t x` continuous and convex on the
  simplex for `t < T`, `F t` (`t < T`) and `G` continuous on the simplex.
  Each is implied by the corresponding hypothesis of `exists_equilibrium` /
  `exists_bellman_equilibrium` / `exists_unique_path`, and strictly weaker.
* Sufficiency: the game reads `L t`, `F t` only for `t < T` (`controlCost`,
  `envCost` over `range T`; `J`, `V`, `persp` via `t < T` / `Fin T`) and reads
  `F t`, `G` only at `m t`, which in any equilibrium is a flow, hence in the
  simplex for `t ≤ T`. Continuity of `L t x` on the compact simplex makes the
  perspective continuous at zero mass; convexity gives convex best replies;
  Kakutani applies (GMS 2010 / relaxed formulation). Sound.
* Conclusions are the same as in `Existence`/`Bellman`; uniqueness is over
  equilibria of the original `g` with `StrictMonotone'` on distributions only,
  matching Lasry–Lions. Non-vacuous (`example₁` satisfies all hypotheses).

## 2. Regularization — OK

* `regularize` keeps `T`, `m₀`, `m₀_dist`; `flow_regularize` unconditional: correct.
* `extF t` / `extG` are Tietze extensions when the hypotheses hold (and `t < T`),
  `0` otherwise; both branches continuous, so `continuous_extF/G` unconditional
  is correct. `exists_continuous_extension` is true (simplex closed in a finite-
  dimensional space; codomain a finite product of `ℝ`).
* `cost_regularize`, `J_regularize` carry `hF`, `hG` and `∀ t ≤ T, m t ∈ distSet`,
  exactly what is needed (`J` at `t ≥ T` reads `G (m T)`).
* `continuousOn_L_regularize`, `convexOn_L_regularize`: `regularize.distSet` is
  definitionally `distSet` (pinned by `frozen_mfgw_distSet_eq`); the `t ≥ T`
  branch is `0`, convex on the convex simplex (`convex_distSet`). Correct.
* `isEquilibrium_of_regularize` returns the original equilibrium plus the
  in-simplex property of `m`; true and sufficient. Bellman optimality transfers
  via `J_regularize` (quantifies over all admissible `β`, `t ≤ T`).

## 3. Frozen statements — OK

The three `frozen_mfgw_*` statements match the library verbatim (library uses
`variable {g}`, frozen uses `{g : Game X}`; hypothesis names, order and
conclusions identical). `frozen_mfgw_distSet_eq` pins `distSet`.

## 4. Round-1 MINOR points

* "its equilibria ... are those of the original game" (overclaimed equivalence)
  — **addressed**: now "are equilibria (Bellman-optimal ones) of the original
  game; only this direction is proved and needed".
* Cost-equality claim silent on `hF`/`hG` — **addressed**: "given the new
  hypotheses, the same population costs and the same individual costs-to-go
  against any path of distributions".
* "minimal" hypotheses — **addressed** in `ExistenceWeak.lean`: title now
  "under weakened continuity", plus the gloss "sufficient, not necessary".

## 5. Residual items

* **MINOR** — `Frozen.lean` header still reads "MFG existence under minimal
  continuity"; the round-1 fix to "weakened" was not carried over there.
* **MINOR** — Module docstring: "the reviewers of both files flagged the
  stronger hypotheses" is process meta-commentary in a library docstring;
  suggest dropping it or replacing with a neutral "these are stronger than
  needed".
* OK (optional) — `Existence.lean`'s "Hypotheses" paragraph says its
  hypotheses are stronger than necessary; a pointer to `MFG/ExistenceWeak`
  would help readers, but nothing there is wrong.
