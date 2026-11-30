# Review: macro batch 42 (Cass–Balasko–Shell criterion)

Date: 2026-11-30. Module: `Macro/OLG/CassCriterion.lean` (plus a docstring
update in `Macro/OLG/Samuelson.lean`); frozen statements in
`Audit/Statements/MacroBatch42.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee checked the MRS price recursion and timing, the
Pareto definitions (weak dominance, initial old included), the criterion
against Balasko–Shell's `∑ 1/‖p_t‖ = ∞` with uniform bounds, the
competitive-equilibrium definition (lifetime budgets, outside claim of the
initial old, market clearing), and the autarky and golden-rule corollaries.
No major issues.

Round 1 fixed (minor/nit):
- `Samuelson.lean` docstring said optimality of the golden rule and of autarky
  for `ω₂ ≥ β ω₁` was not formalized; now points to this module.
- `M ≥ 0` (nonnegative fiat money, in numéraire units) disclosed; with `M < 0`
  the golden rule would be an equilibrium for all parameters.
- Added `isWalrasEquilibrium_of_isMonetaryEquilibrium` linking the stationary
  monetary equilibrium of `Samuelson.lean` to the new notion.
- Renamed `IsSeqEquilibrium` → `IsWalrasEquilibrium` (date prices, lifetime
  budgets).
- Citations: "pure-exchange analogue of Cass (1972)"; full Okuno–Zilcha
  reference; dropped unverified Balasko–Shell numbering.
- Iff wording moved to `golden_isWalrasEquilibrium_iff`; comment on strict
  positivity in feasibility (log utility; `Real.log 0 = 0`); scope stated as
  this economy only.

Round 2: accept. Nits applied: dropped redundant `hM` in the linking theorem;
header says the Walras notion "corresponds to" the sequential-markets
equilibrium, proved for the stationary monetary equilibrium.

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 35/35 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch42.
- nanoda: 27,768 declarations, no typechecker errors (usual 1 pretty-printer error).
