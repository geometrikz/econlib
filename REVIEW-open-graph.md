# Review: GE/OpenGraphExistence.lean (batch 28)

## What the file proves
`exists_equilibrium_openGraph` is a special case of Mas-Colell (1974) and Gale–Mas-Colell (1975), proved with the Shafer–Sonnenschein method. It covers finitely many consumers whose strict preferences need not be transitive or complete. Each preference must:
- have an open graph;
- have convex upper sections;
- be irreflexive;
- be monotone.

Endowments must be strictly positive. The conclusion gives:
- prices in the simplex;
- affordable bundles with no strictly better affordable bundle;
- exhausted budgets;
- ∑x ≤ ∑e;
- complementary slackness pᵢ(∑eᵢ − ∑xᵢ) = 0.

The proof applies Kakutani to the price best response times the convex hulls of the truncated best responses of the utility U(x,y) = min(1, dist((x,y), graphᶜ)). A lower-semicontinuity argument handles the value function, which needs positive wealth. A final convexity step removes the truncation.

The witness `cycP` is y ≻ x ⟺ v(x)·(y − x) > 0 with v(x) = (1, 1/2 + x₀²/4). It cycles: (1,1) ≻ (0,2) ≻ (2,0) ≻ (1,1). `cycP_no_utility` shows no utility is strictly increasing along ≻, yet `cycP_exists_equilibrium` shows an equilibrium exists.

## Dropping spaciousness (from batch 26)
I set this aside. I found no published theorem giving a continuous, strictly order-preserving utility for monotone strict preferences with open sections when spaciousness is dropped; Peleg (1970) assumes it. I also found no counterexample. My own example shows the ray construction fails without spaciousness, but that example still has some utility. The direct route above, which needs no utility at all, gives the Mas-Colell-type existence for finitely many traders.

## Adversarial review (context-isolated, statements only)
Verdict: **no statement bugs**. Concerns and how each was resolved:
1. **Header wording was backwards** ("free goods are in excess supply"). *Fixed:* now "goods in excess supply are free".
2. **False causal claim.** The docs said ≻ cycles because v is "non-integrable / not a gradient". That is false: with two goods v is integrable, and tangent-half-space comparisons can cycle even for gradients. *Fixed:* the docs now say the comparison is against the tangent half-space, which need not be transitive.
3. **Hypotheses stronger than the originals.** *Documented under Scope:*
   - openness and convexity hold on all of ℝ^ι × ℝ^ι, not only on the orthant;
   - convex upper sections are stronger than x ∉ conv P(x);
   - e ≫ 0 is required;
   - pure exchange only.
   *Fixed:* the title is now "a special case of" Mas-Colell and Gale–Mas-Colell.
4. **Suggested addition:** budget exhaustion. *Added* to the conclusion. A strong-monotonicity corollary giving p ≫ 0 and exact clearing is noted in Scope but not proved.
5. **Minor:** the witness exhibits intransitivity only, not incompleteness. That is acceptable, because the theorem's scope covers both.

## Mechanical checks
- `#print axioms` on 8 main declarations: `[propext, Classical.choice, Quot.sound]`.
- leanchecker on EconLean.GE.OpenGraphExistence: exit 0.
- nanoda on the 3 main theorems: 31549 declarations, no typechecker errors (only the usual pretty-printer note).
- No sorry; the file compiles with no warnings.
