# Review: nonlinear transition paths near a steady state (Bridges/Equilibrium/TransitionPath), batch B17

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): every bound re-derived by hand (ball-contraction engine; feedback form rate ‖A‖+κ, size bound, first- and second-order linearization errors; market-clearing form newton u = Lb − L(Hu − Ju), rate ‖L‖κ, first- and second-order bounds; example constants); convergence correctly claimed linear (qⁿ), uniqueness consistently local. Should-fixes applied: overview "second order" qualified (O(κ‖b‖) in general, O(‖b‖²) under the quadratic bound); redundancy of 0 ≤ M noted; any invertible J allowed and L b is first order only when J = DH(0); example quadratic bounds added (example_N_quadratic, example_R_quadratic, M = 1/8). Round 2 (PASS): all items fixed; nits applied (NewtonHyp docstring repeats the J caveat; for ρ > 0 the quadratic bound itself forces J = DH(0)).

Reverifiers: #print axioms standard only (30 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (17757 decls). Full `lake build` clean (8992 jobs). Blueprint sec:transition_path builds, 0 undefined references, all \lean names checked.

## Round 1

**Verdict: PASS with should-fix**

Subject: `out/TransitionPath.lean` (namespace `Econ.TransPath`). Every bound was re-derived by hand. No statement is false, vacuous or misleading. The should-fix items are docstring precision and redundant hypotheses.

## Re-derivations

**Engine (`IsBallContraction`).**
- `radius_nonneg`: `0 ≤ ‖T 0‖ ≤ (1-q)ρ` and `1-q > 0`, so `ρ ≥ 0`. A negative `ρ` therefore makes the structure unsatisfiable, which is consistent and not a hidden vacuity, since the lemma exposes it.
- `mapsTo`: `‖T u‖ ≤ ‖T u - T 0‖ + ‖T 0‖ ≤ qρ + (1-q)ρ = ρ`. OK.
- Existence: the closed ball is complete in a `CompleteSpace`, `T` maps it into itself and is a `q`-contraction there, so Banach applies. `CompleteSpace` is correctly required only for existence.
- Uniqueness: `‖u-v‖ ≤ q‖u-v‖` with `q < 1`. OK without completeness.
- `iterate_dist_le`: the iterates stay in the ball (`mapsTo`), and induction gives `‖Tⁿx - u‖ ≤ qⁿ‖x-u‖`. OK.

**Feedback form.**
- Contraction: `F u - F v = A(u-v) + (N u - N v)`, so the Lipschitz constant is `‖A‖+κ`.
- Centre: `F 0 = b + A0 + N0 = b`, and `‖b‖ ≤ (1-‖A‖-κ)ρ`. This matches the `center` field with `q = ‖A‖+κ`.
- The docstring claim "first round from 0 gives b" is correct.
- `norm_N_le`: `N0 = 0`, and `0` lies in the ball (`ρ ≥ 0` follows from `shock`), so `‖Nu‖ ≤ κ‖u‖`.
- `norm_nlge_le`: `‖u‖ ≤ ‖b‖ + ‖A‖‖u‖ + κ‖u‖`, so `‖u‖ ≤ ‖b‖/(1-‖A‖-κ)`. OK.
- `norm_sub_linear_le_N`: `u - v = A(u-v) + N u`, so `‖u-v‖(1-‖A‖) ≤ ‖Nu‖`. It needs only `‖A‖<1` and no ball, as stated. OK.
- `norm_sub_linear_le`: `κ‖u‖/(1-‖A‖) ≤ κ‖b‖/((1-‖A‖)(1-‖A‖-κ))`. The constant matches.
- `norm_sub_linear_le_sq`: `M‖u‖²/(1-‖A‖) ≤ M‖b‖²/((1-‖A‖)(1-‖A‖-κ)²)`. The constant and the power on `(1-‖A‖-κ)` match. This is genuinely O(‖b‖²) with `κ` and `ρ` fixed.
- The `C²` with `DN(0)=0` remark is consistent with the `M` hypothesis: Taylor gives `M = sup‖D²N‖/2` on the convex ball.

**Market-clearing form (simplified / chord Newton, fixed Jacobian).**
- Write `R = H - J`. Then `newton u = u - L(Ju + Ru - b) = Lb - L(Ru)`. This uses `left_inv`, and `newton_eq` is correct.
- Contraction: `‖L(Ru) - L(Rv)‖ ≤ ‖L‖κ‖u-v‖`.
- Centre: `newton 0 = Lb - L(H0 - J0) = Lb`, and `‖Lb‖ ≤ (1-q)ρ`. OK.
- `newton_fixed_iff`: `L(Hu - b) = 0 ⇔ Hu = b`. `L` is injective because `J∘L = id` (`right_inv`). OK.
- `norm_sub_first_order_le_R`: `u - Lb = L(Hu) - L(Ju) - ... = -L(Ru)` when `Hu = b`. So `‖u - Lb‖ ≤ ‖L‖‖Ru‖`. OK.
- `norm_path_le`: `R0 = 0` gives `‖Ru‖ ≤ κ‖u‖`, so `‖u‖ ≤ ‖Lb‖ + q‖u‖`. OK.
- First order: `‖L‖κ‖u‖ ≤ q‖Lb‖/(1-q)`. This matches `‖L‖*κ*‖L b‖/(1-‖L‖*κ)`.
- Second order: `‖L‖M‖u‖² ≤ ‖L‖M‖Lb‖²/(1-q)²`. Matches.
- The convergence rate is linear, `qⁿ`. The docstrings correctly say "quasi-Newton" and make no quadratic or Kantorovich claim. This matches the ABRS solver, which reuses the steady-state Jacobian.

**Example (`ℕ →ᵇ ℝ`, sup norm).**
- `‖exA‖ = 1/2`.
- `exN`: `(u²-v²)/8 = (u-v)(u+v)/8` and `‖u+v‖ ≤ 2` on the unit ball, so the Lipschitz constant is `1/4`. OK.
- `FeedbackHyp`: `‖A‖+κ = 3/4 < 1`, and `(1-‖A‖-κ)·1 ≥ 1/4 ≥ ‖b‖`. OK. The upper bound `‖exA‖ ≤ 1/2` is enough.
- `example_ne_linear`: both equations together give `N u = 0`, so `u² = 0`, so `u = 0`, so `b = 0`. Contradiction. Correct.
  - It does not need the ball.
  - It is an implication, but `example_existsUnique` supplies a witness for small `b`, so it is not vacuous.
- `exH`: `H u - J u = u - u/2 - u/2 - N u = -N u`.
  - `R` is therefore `1/4`-Lipschitz, and `H0 = 0`.
  - `J = 1/2` is indeed `DH(0) = 1 - A - DN(0)`, and `L = 2` is its two-sided inverse.
  - `‖L‖κ ≤ 1/2 < 1`, and `‖Lb‖ ≤ 2‖b‖ ≤ 1/2 ≤ (1 - ‖L‖/4)`. OK. This uses only `‖exL‖ ≤ 2`; it holds with equality at `‖b‖ = 1/4`.
- `example_clear_iff`: `u - Au - Nu = b ⇔ u = b + Au + Nu`. Correct.

**Docstring vs statement.**
- Local uniqueness is stated as "in the ball" and the Scope paragraph says so. There is no global overclaim.
- The `PartialGeneral` cross-reference is accurate: `one_le_norm_of_invariant` needs a nonzero invariant functional, and the Scope wording reflects that.

## Must-fix

None.

## Should-fix

1. **Header overview overclaims slightly.** The opening paragraph says, unconditionally, "the linear (first-order) path is accurate to second order in the size of the shock".
   - Under `FeedbackHyp` / `NewtonHyp` alone, the proven error is only `O(κ‖b‖)`.
   - Second order needs the extra quadratic bound `hM` (`‖N u‖ ≤ M‖u‖²`, or `‖Hu - Ju‖ ≤ M‖u‖²`).
   - The Results bullets get this right; the overview sentence should add "when the nonlinearity is quadratic (e.g. `C²` with zero derivative at the steady state)".
2. **Redundant hypothesis `hM0 : 0 ≤ M`** in `norm_sub_linear_le_sq` and `norm_sub_first_order_le_sq`. It is derivable from the other hypotheses.
   - If `u ≠ 0`, then `0 ≤ ‖N u‖/‖u‖² ≤ M`.
   - If `u = 0`, then `b = 0` (feedback form), so `v = 0` and the claim is `0 ≤ 0`. In the Newton form, `u = 0` gives `b = H0 = 0`, so `Lb = 0`.
   - It is harmless but could be dropped. Also, a negative `M` together with `ρ > 0` on a nontrivial `E` makes `hM` unsatisfiable, which is another reason the extra hypothesis adds nothing.
3. **"Steady-state Jacobian" is not enforced.** `NewtonHyp` allows any invertible `J`.
   - All the theorems remain true for any such `J`. But "first-order path `L b`" deserves that name only when `J = DH(0)`.
   - Under `hM`, the condition is forced whenever `H` is differentiable at 0. Under the plain Lipschitz hypothesis it is not: any `J` close enough to `DH(0)` works, and the method is then a chord method.
   - Suggest a one-line docstring note: "J need not equal DH(0); κ measures how far it is."
4. **Optional non-vacuity for the second-order hypothesis.** The example satisfies `hM` with `M = 1/8` in the feedback form (`‖u*u‖ ≤ ‖u‖²`) and in the Newton form (`R = -N`). Stating this would show the `_sq` theorems are not vacuous. Their hypotheses are visibly satisfiable, so this is low priority.

## Frozen-file match

I compared the statements by script (whitespace-normalised signatures).
- All 17 `frozen_tp_*` theorem statements that mirror source theorems match exactly:
  - engine: 3
  - feedback: 4
  - Newton: 4
  - examples: 4 including `example_hyp`
- The name collisions `isNLGE_iff` and `newton_eq` are intended definition pins, not copies, and are faithful:
  - `IsNLGE ↔ u = b + A u + N u` (`Iff.rfl`)
  - `feedback = b + A u + N u` (`rfl`)
  - `newton = u - L (H u - b)` (`rfl`)
- Structure pins: the fields of `IsBallContraction` (4), `FeedbackHyp` (5) and `NewtonHyp` (7) are listed in source order with identical bodies.
- Definition pins: `exA`, `exN`, `exH`, `exJ` and `exL` are restated exactly. `id ℝ (ℕ →ᵇ ℝ)` versus `id ℝ _` elaborates identically.
- Not frozen (auxiliary, acceptable): `radius_nonneg`, `zero_mem`, `mapsTo`, `contraction`, `norm_N_le`, `norm_sub_linear_le_N`, `newton_fixed_iff`, `norm_sub_first_order_le_R`, `norm_path_le`, `exA_norm`, `exN_lip`, `exL_norm`.

## Round 2

**Verdict: PASS**

Subject: `out/TransitionPath.lean` (namespace `Econ.TransPath`), round 2. Compared with round 1 (`diff ctx/TransitionPath.lean out/TransitionPath.lean`), only docstrings changed, plus two new example lemmas. No existing statement changed.

## Round-1 items

1. **Overview "second order" qualifier.** Addressed. The overview now says "within `O(κ ‖b‖)` of it, and within `O(‖b‖²)` when the nonlinearity is quadratically small near the steady state". This matches the hypotheses.
2. **Redundant `hM0 : 0 ≤ M`.** Kept, but the overview now says it is "redundant but harmless". Acceptable: it is a harmless extra hypothesis and is consistent with the frozen copies. I re-checked that it is redundant: if `u ≠ 0`, then `M ≥ ‖N u‖/‖u‖² ≥ 0`; if `u = 0`, both sides of the bound are 0.
3. **`J` need not be `DH(0)`.** Addressed. The overview says the theorems hold for any invertible `J`, that `L b` is the first-order path only when `J = DH(0)`, and that the quadratic bound forces this. That last claim is correct, and slightly understated: given `H 0 = 0` and `ρ > 0`, the bound `‖H u − J u‖ ≤ M‖u‖²` on the ball by itself makes `H` Fréchet-differentiable at 0 with `DH(0) = J`. No separate differentiability assumption is needed.
4. **Quadratic bound in the example.** Addressed by `example_N_quadratic` and `example_R_quadratic`, and the overview mentions both.

## Re-derivations

- **Engine.**
  - `‖T u‖ ≤ ‖T u − T 0‖ + ‖T 0‖ ≤ qρ + (1−q)ρ = ρ`, so `T` maps the ball into itself.
  - The ball is closed in a complete space, so Banach's fixed-point theorem gives existence.
  - Uniqueness follows from `‖u−v‖ ≤ q‖u−v‖` with `q < 1`.
  - Iterates satisfy `‖Tⁿx − u‖ ≤ qⁿ‖x−u‖`.
  - `ρ < 0` is excluded by `center` and `q < 1` (`radius_nonneg`). This is not a hidden vacuity.
- **Feedback form.**
  - The Lipschitz constant is `‖A‖+κ`. `F 0 = b`, so `center` is exactly `shock`.
  - `‖u‖ ≤ ‖b‖ + (‖A‖+κ)‖u‖` gives `‖u‖ ≤ ‖b‖/(1−‖A‖−κ)`.
  - `u − v = A(u−v) + N u`, so `‖u−v‖ ≤ ‖N u‖/(1−‖A‖)`.
  - Combining the two: the first-order error is at most `κ‖b‖/((1−‖A‖)(1−‖A‖−κ))` and the second-order error at most `M‖b‖²/((1−‖A‖)(1−‖A‖−κ)²)`. Both constants match the statements.
  - Every denominator is positive because `κ ≥ 0` and `‖A‖+κ < 1`, so there is no division-by-zero escape.
- **Market-clearing form (chord / quasi-Newton).**
  - With `R = H − J` and `left_inv`: `newton u = u − L J u − L R u + L b = L b − L R u`.
  - The contraction constant is `‖L‖κ`, and `newton 0 = L b` because `R 0 = 0`.
  - At a fixed point, `L(H u − b) = 0`, and `L` is injective by `right_inv`, so `H u = b`.
  - `‖u − L b‖ ≤ ‖L‖‖R u‖`, with `‖u‖ ≤ ‖L b‖/(1−q)`.
  - Hence the first-order error is at most `q‖L b‖/(1−q)` and the second-order error at most `‖L‖M‖L b‖²/(1−q)²`. Both match.
  - The convergence claimed is linear (rate `qⁿ`), with no quadratic or Kantorovich overclaim. That is right for ABRS-style reuse of the steady-state Jacobian.
- **Example (`ℕ →ᵇ ℝ`, sup norm).**
  - `‖A‖ = 1/2`.
  - `exN u − exN v = (u−v)(u+v)/8` and `‖u+v‖ ≤ 2` on the unit ball, so `κ = 1/4`.
  - `(1 − 1/2 − 1/4)·1 = 1/4 ≥ ‖b‖`.
  - `‖u*u‖ ≤ ‖u‖²` (sup norm is submultiplicative), so `‖exN u‖ ≤ ‖u‖²/8` holds globally, which is stronger than on the ball.
  - `exH u − exJ u = u − u/2 − N u − u/2 = −N u`, so the same bound holds for the market-clearing remainder.
  - `‖L‖κ ≤ 1/2` and `‖L b‖ ≤ 1/2 = (1 − 1/2)·1`.
  - `J = 1/2` really is `DH(0)`, since `DN(0) = 0`. So in the example `L b = 2b` is the genuine first-order path.
  - `example_ne_linear`: the two equations together give `N u = 0`, so `u = 0`, so `b = 0`. The statement is not vacuous because `example_existsUnique` supplies a witness.
  - Sanity check of the `_sq` bound in the example: `32·(1/8)‖b‖² = 4‖b‖²`.
- **Economics.**
  - BKM's MIT-shock device (the linear IRF approximates the nonlinear response to small shocks) is captured by `norm_sub_linear_le(_sq)`.
  - The ABRS quasi-Newton solver with a fixed Jacobian is captured by `newton_iterate_le`.
  - The Scope paragraph correctly says: uniqueness is local only; the Lipschitz bounds are assumed, not derived; and the feedback form needs a damped or truncated `A` because of `one_le_norm_of_invariant`. That cross-reference matches `ctx/PartialGeneral.lean`, which needs a nonzero invariant functional.

## Must-fix

None.

## Should-fix

None blocking. Optional nits:
- The docstring of `newton` ("the steady-state Jacobian's inverse `L`") and the `NewtonHyp` docstring ("the first-order path `L b`") still name `J` as the Jacobian locally. The caveat that `J` is not forced to be the Jacobian lives only in the module overview. A one-clause repeat in the `NewtonHyp` docstring would help readers who jump straight to it.
- The overview could say that the quadratic bound itself implies `DH(0) = J` when `ρ > 0`, rather than "when `H` is differentiable at 0". The current wording is true, just weaker than it needs to be.

## Frozen-file match

I compared the files by script, with whitespace normalised.
- All 19 frozen theorems that mirror source theorems match the source signatures exactly:
  - engine: 3
  - feedback: 4
  - Newton: 4
  - example: 8, including `example_hyp`, `example_N_quadratic` and `example_R_quadratic`
- Two name collisions are intended definition pins, not copies, and both are faithful:
  - `frozen_tp_isNLGE_iff` restates `IsNLGE` as `u = b + A u + N u`, proved by `Iff.rfl`.
  - `frozen_tp_newton_eq` restates `newton` as `u − L (H u − b)`, proved by `rfl`.
- `frozen_tp_feedback_eq` matches `feedback`.
- `frozen_tp_isBallContraction_iff` (4 fields), `frozen_tp_feedbackHyp_iff` (5) and `frozen_tp_newtonHyp_iff` (7) list every field in source order with identical bodies.
- The `exA`, `exN`, `exH`, `exJ` and `exL` pins restate the definitions exactly. `id ℝ (ℕ →ᵇ ℝ)` and `id ℝ _` elaborate the same.
- Not frozen, which is acceptable because they are auxiliary: `radius_nonneg`, `zero_mem`, `mapsTo`, `contraction` (×2), `norm_N_le`, `norm_sub_linear_le_N`, `newton_fixed_iff`, `norm_sub_first_order_le_R`, `norm_path_le`, `exA_norm`, `exN_lip`, `exL_norm`, and the source `isNLGE_iff` / `NewtonHyp.newton_eq` lemmas.
