# Review: behavioral round 36 (Eisenberg–Noe clearing in financial networks)

File: `EconLean/Networks/EisenbergNoe.lean` (namespace `Econ.EisenbergNoe`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXVI.lean` (13 theorems).
Blueprint: `def:en-clearing`, `thm:en-clearing` in a new section "Financial contagion: clearing
payments" at the end of behavioral.tex (catalog A11.4 foundation; AOT phase transition not done).

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: relative liabilities (x/0 = 0 convention), clearing map, limited liability
and absolute priority faithful to EN Definition 1; Tarski bounds correct (EN Thm 1); e ≫ 0
uniqueness a genuine special case of EN regularity; equity results correct; both examples are
genuine witnesses. MINOR findings, addressed:
1. Self-liabilities were allowed: added field `L_self : ∀ i, L i i = 0`.
2. `clearing_le_of_e_le` is more general than the header said: header reworded.
3. `chain_contagion` now quantifies over every clearing vector of `chain`.
4. Header says AOT add senior outside liabilities and liquidation recovery (not a special case)
   and that there are no default costs.
5. Uniqueness cited as "EN Thm 2 with the sufficient condition e ≫ 0".
6. `eq_of_le_of_pos` got a docstring.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8228 jobs), no warnings.
- `#print axioms` on 13 library + 13 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: EisenbergNoe and BehavioralXXXVI pass.
- leanexport + nanoda: 10150 declarations, no typechecker errors.
