# Review: macro batch 40 (overborrowing, Fisherian amplification)

Date: 2026-11-30. Module: `Macro/Open/Overborrowing.lean`; frozen statements
in `Audit/Statements/MacroBatch40.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the date-1 household KKT conditions,
nontradable clearing `p = c₁`, the binding closed forms, the crisis
threshold `d̄`, the `1/(1 − κ)` multiplier, the wedge
`κ/(1 − κ)(1/c₁ − 1/c₂)`, the planner's derivative and the private Euler
equation `1/c₀ = 1/c₁`, and confirmed the collateral constraint is
Bianchi's (`κ^T = κ^N`).

Round 1 (revise) fixed:
- major: welfare and overborrowing were stated on closed-form surrogates;
  added `crisis_iff`, `eq1_of_crisis`, `eq1_unique_of_crisis`, and
  `overborrowing` now ranges over every date-1 equilibrium at `d > d_CE`.
- major: "planner borrows less" was not stated; added `hasDerivAt_W`,
  `IsCE0`, `IsPlannerOpt` (planner chooses `d`, maximizes equilibrium
  welfare over all debt levels) and `planner_borrows_less` (`d_SP < d_CE`).
- minor: `amplification` over two crisis equilibria with the price
  channel; `private_effect` at a given price with the fixed point;
  `κ < 1` role disclosed; non-vacuity example.

Round 2 (accept). Minor done: `planner_example` (κ = 1/2, y₀ = 8/5,
y₁ = 1, y₂ = 26: `d_CE = 7/15`, `d_SP = 0`) shows the hypotheses of
`planner_borrows_less` hold together. (The referee's numeric guess of a
planner optimum above `d_CE` in another calibration was an algebra slip:
there `W'(2/3) < 0` and the root lies in `(0, 1/2)`.) Nits: `hhC1`
argmax condition stated in its docstring; κ ≥ 1 claim softened.
Not done: the no-crisis converse (slack CE is constrained efficient).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 18/18 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch40.
- nanoda: 27,647 declarations, no typechecker errors (usual 1 pretty-printer error).
