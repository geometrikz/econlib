# Review: uniform asset bound across interest rates (Macro/HA/AssetBoundUniform)

Disposition: two context-isolated adversarial rounds. Round 1: statements OK; module docstring's market-clearing sentence was vacuous for this economy (no clearing rate in [1/10,1/5]); fixed by replacing it with a scope note, adding looseness and capped-vs-uncapped caveats, and updating the stale scope bullet in Macro/HA/AssetBound. hgc kept (needed by policy_lt_self). Round 2: all OK, all round-1 findings resolved.

Reverifiers: #print axioms standard only; leanchecker exit 0; nanoda clean (37714 decls).

## Round 1
# Review: `Macro/HA/AssetBoundUniform` (frozen statements)

Files: `out/AssetBoundUniform.lean`, `out/Frozen.lean` (Frozen copies match the module verbatim).

## Verdicts

| Theorem | Verdict |
|---|---|
| `risky_cap_slack_uniform` (+ frozen copy) | **OK** (statement); docstring context MINOR |
| `risky_cap_slack_uniform_exists` (+ frozen copy) | **OK** |
| Module docstring | **MINOR, bordering on WRONG**: the market-clearing sentence is vacuous for this economy |

## Checks

**(1) Is `riskyEconomy` nondegenerate?** Mostly yes.
- Income risk is real: e ∈ {0, 2} i.i.d. with probability 1/2 each, L = 1, and the zero-income state together with u'(0) = ∞ creates a precautionary motive.
- Arithmetic checked: CDFirm.half (α = 1/2, δ = 1/10) gives w(r) = 1/(4(r + 1/10)), which lies in [5/6, 5/4]. So ȳ ≤ 5/2, β(1+r) ≤ 3/5, ȳ/(1 − 0.36) = 125/32 < 4 ≤ r·40, and ȳ/(1+r) < 40. All hypotheses of `household_cap_slack` hold uniformly.
- The conclusions are not vacuous. S = [0, 50] contains states with a ≥ 40. With cash on hand ≥ 1.1·50 > 50, saving at the cap is feasible, so `g < 50` is a real claim and does not follow from the types.
- **Economically, though, the cap is nowhere near binding, and the interval is far from the relevant region.** 1/β − 1 = 1, and β(1+r) ∈ [0.55, 0.6] is very impatient. I solved the model numerically (value function iteration on a 3001-point grid). The ergodic set is about [0, 0.36] at r = 0.1 and [0, 0.29] at r = 0.2, and g(50, ·) ≈ 13–17. A = 40 is a correct but very loose bound. This is fine for a witness, but the result shows little about the region where Aiyagari's cap question is hard (β(1+r) ↑ 1).

**(2) Hypotheses and conclusion.**
- The hypothesis `policy s = {g s}` plus continuity is satisfiable. `_exists` proves this at every r, and Berge plus strict concavity give a single-valued continuous policy.
- `hgc` is probably redundant: a single-valued uhc correspondence is continuous. It is harmless.
- "Cap slack" is stated as `∀ s, g s < 50` for the *capped* problem's policy. This is the standard reading. The caveat that the capped and uncapped solutions coincide is not proved; it is recorded only in `AssetBound`'s scope notes and is not repeated in the new module (see fix 3).

**(3) Overclaims.**
- Module docstring: *"In particular, whatever interest rate clears the capital market, the imposed cap is slack there."* As logic it is a conditional, but for this economy it is **vacuous**. Numerically, aggregate supply is about 0.17 at r = 0.1 and 0.14 at r = 0.2. Demand K_d(r) = (0.5/(r + 0.1))² is 6.25 at r = 0.1 and 2.78 at r = 0.2. Supply is far below demand on the whole interval [1/10, 1/5], so no r in the interval clears the market. The upper boundary condition `hhi` of `exists_stationary_equilibrium` fails. The actual market-clearing r lies below −0.05 (supply 0.53 vs demand 100 at r = −0.05), so it is near −δ, where R < 1 and this file says nothing.
- Uniqueness: nothing is claimed. Good.
- `_exists` docstring: accurate.
- `AssetBound`'s scope note ("`household_cap_slack` holds at one r … no uniform bound over [r_lo, r_hi] … is given") is now stale.

**(4) Quantification of "every stationary distribution lives on [0, 40]".**
- This is correct. The statement quantifies over every `hgm`, every `μ` with `[IsProbabilityMeasure μ]`, and every `Kernel.Invariant (policyKernel riskyEconomy.Q g hgm) μ`, and concludes `μ {a > 40} = 0`. Assets are ≥ 0 by the subtype, so this means support in [0, 40].
- The kernel uses `riskyEconomy.Q`, which is the same Q as in `household.slice r`.
- In `_exists`, the bound is again universal over ν, and existence of μ is separate. Proof irrelevance makes the existential `hg` harmless.

## Suggested fixes (docstrings only; the statements can stay frozen)

1. Replace the "whatever interest rate clears the capital market" sentence with something like: *"The interval contains no market-clearing rate: aggregate saving (about 0.15) is far below capital demand (2.8–6.25) throughout [1/10, 1/5], so this does not locate a stationary equilibrium. The equilibrium r of this economy lies below 0 (R < 1), outside the scope of the bound."* Alternatively, drop the sentence.
2. Add to Scope: β(1+r) ≤ 3/5 is far from 1. The bound A = 40 is loose (the numerical ergodic set is ⊂ [0, 0.4]), and the uniform bound depends on r ≥ r_lo > 0. It blows up as r_lo ↓ 0.
3. Repeat the "meaning of slack" caveat from `AssetBound`: the theorem is about the capped problem's policy, and equality with the uncapped problem is not proved.
4. Update the stale scope bullet in `Macro/HA/AssetBound` to point to `risky_cap_slack_uniform`.
5. Optional: drop `hgc` from `risky_cap_slack_uniform` if it can be derived from single-valuedness. Not required.

## Round 2
# Review round 2: `Macro/HA/AssetBoundUniform` (frozen statements)

Inputs: `out2/AssetBoundUniform.lean`, `out2/Frozen.lean`, `out2/blueprint-aiyagari.tex` (thm:asset_bound_uniform), `out2/support/`.

## Verdicts

| Item | Verdict |
|---|---|
| `risky_cap_slack_uniform` (+ frozen copy) | **OK** |
| `risky_cap_slack_uniform_exists` (+ frozen copy) | **OK** |
| Module docstring | **OK** (round-1 overclaim removed) |
| Blueprint thm:asset_bound_uniform | **OK** |

Frozen.lean matches the module verbatim, apart from namespace qualification (`AiyagariEconomy.` prefix) and line breaks.
`support/AssetBoundUniform.lean` is identical to `out2/AssetBoundUniform.lean`.
Parameters checked in `support/AssetBound.lean`: `β = 1/2`, `kbar = 50`, `rlo = 1/10`, `rhi = 1/5`. These match the docstrings.

## Status of round-1 findings

1. **Vacuous "whatever rate clears the market" sentence**: RESOLVED. It is replaced by an explicit Scope bullet. The bullet says `[1/10, 1/5]` contains no market-clearing rate, gives saving of about 0.15 against demand of 2.8–6.3, labels this numerical and not formalized, and says the equilibrium r < 0 is outside scope. The blueprint repeats this ("partial-equilibrium statement").
2. **Looseness of A = 40 and blow-up as r_lo ↓ 0**: RESOLVED (Scope bullet 3 and the blueprint).
3. **Capped vs uncapped policy caveat**: RESOLVED (Scope bullet 4, which points to `AssetBound`).
4. **Stale scope bullet in `AssetBound`**: RESOLVED. It now points to `Macro/HA/AssetBoundUniform`.
5. **Optional removal of `hgc`**: KEPT BY DESIGN. Accepted. The hypothesis is satisfiable, and `_exists` supplies a continuous g with the required properties, so the hypotheses are not vacuous. Single-valued optimal policies are continuous here (Berge), so `hgc` loses no generality. The blueprint wording ("for any continuous optimal policy g") is consistent with it.

## Re-checks

- Arithmetic in the docstring and the blueprint holds:
  - w(r) ≤ 5/4, so ȳ ≤ 5/2.
  - β(1+r) ≤ 3/5, so 1 − (β(1+r))² ≥ 16/25 and ȳ/(16/25) = 125/32 < 4 = C*.
  - C* ≤ r·40 for r ≥ 1/10, and 40 < 50.
- The quantifiers are correct.
  - The main theorem holds for every r in the interval and every single-valued continuous optimal g.
  - The stationary-distribution claim holds for every measurability proof, every probability measure μ, and every μ invariant under `policyKernel riskyEconomy.Q g hgm`.
  - μ{a > 40} = 0 together with S = [0, 50] gives "lives on [0, 40]".
  - `_exists` gives existence for every r and a universal bound over all invariant ν.
- Nondegeneracy: the conclusions are not vacuous, for the round-1 reasons. States with a ≥ 40 exist, and saving at the cap is feasible there.
- Names are accurate. "uniform" refers to the r-uniform bound. "_exists" extends `risky_cap_slack`, which is stated at r = 1/10, as the docstring says.

## New issues

None of substance. One cosmetic nit: `AssetBound`'s bullet says "the location of the equilibrium r is not given". The new module gives a numerical, unformalized location below 0. The two do not contradict each other, and no change is required.
