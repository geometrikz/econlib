# Review: GE/IntegrableAllocation.lean (batch 15)

Check 1 (context-isolated adversarial reviewer vs Aumann 1964, 1966, Hildenbrand 1974): no WRONG statements.
charEconomyOn, existence (prob and finite nonatomic μ), charEconomyOn_core, witness lemmas: OK. Reviewer confirmed
in a scratch file that the existence theorem applies directly to the witness and that the witness endowment is
essentially unbounded (not_ae_le_logCharC).
WEAK items and responses:
1. Stale name in header (not_ae_le_logEndowC) -> fixed.
2. Docstrings of existence/core theorems now say "special case": compact metric family of jointly continuous,
   strongly monotone utilities; Aumann's ∫e ≫ 0 kept.
3. Witness uses the same amount of both goods (no cross-good heterogeneity) -> not changed; the batch-11 endowSplit
   witness already exercises cross-good heterogeneity in the bounded case, and this witness targets unboundedness.

Check 2: #print axioms: all 9 checked declarations [propext, Classical.choice, Quot.sound];
leanchecker EconLean.GE.IntegrableAllocation OK; nanoda: 49236 declarations, no typechecker errors
(only the usual "Unable to print axioms" note).
