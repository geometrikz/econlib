# Review: behavioral round 49 (Bala–Goyal strict Nash networks, periphery-sponsored star)

File: `EconLean/Networks/BalaGoyalStrict.lean` (namespace `Econ.BalaGoyal`, builds on
`BalaGoyal.lean`, whose header note was updated; no code change there).
Frozen statements: `EconLean/Audit/Statements/BehavioralXLIX.lean` (4 theorems).
Blueprint: `thm:bg-strict` in behavioral.tex, after `thm:bg-two-way`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: `IsStrictNash` is the standard definition; each statement checked by hand;
bounds tight (c = 0, c = 1 for the center star; c < 0 and c > n − 1 for the periphery star);
n = 0, 1 fine. MINOR findings, addressed in the headers:
1. The periphery star is never strict for n ≥ 3 (a leaf can move its link); header now says
   so instead of listing its strictness as a gap.
2. Only existence of strict equilibria, not BG's uniqueness; now stated.
3. "Center star not Nash for c > 1" is not formalized; now stated.
4. Base file header updated.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8498 jobs), no warnings.
- `#print axioms` on 4 library + 4 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: BalaGoyal, BalaGoyalStrict and BehavioralXLIX pass.
- leanexport + nanoda: 8780 declarations, no typechecker errors.
