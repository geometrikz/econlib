# Batch 32 review: the equilibria of a supermodular game form a complete lattice (Zhou 1994)

Module: `EconLean/Games/NashLattice.lean`. Frozen statements: `EconLean/Audit/Statements/Batch32.lean`.
Blueprint: `thm:nash-lattice` in `chapters/games.tex`.

## Step 1: two context-isolated adversarial reviews (proofs stripped)

Both reviewers found no Major issues.

- Reviewer A brute-forced `zhouGame`: it has strategic complements, its equilibria are {000, 010, 100, 111}, and the join of 010 and 100 is 111.
- Reviewer B tested 4,000 random games with increasing differences (1–3 players, chains of length 2–4, many ties in payoffs). No statement failed, including the two-player sublattice result.

The Minor and Nit findings, all applied:

- **Citation.** Zhou is credited with the lattice theorem. Topkis §4.2 and Vives are cited only for the existence of extremal equilibria.
- **Header name.** The header now says `isNash_sup_inf_of_twoPlayers`, the theorem's actual name.
- **New lemmas.** `nashCompleteLattice_sSup_isLeast` and `nashCompleteLattice_sInf_isGreatest` say what the abstract `sSup` and `sInf` are.
- **Scope.** The module docstring and the `nashCompleteLattice` docstring now state the scope:
  - finitely many players,
  - each strategy set a single finite chain,
  - pure strategies,
  - cardinal increasing differences, which is stronger than quasisupermodularity plus single crossing.
- **Packaged lattice example.** `zhouGame_nashCompleteLattice_sup` shows that the lattice join is (1,1,1), not the componentwise maximum.
- **Explicit casts.** `zhouGame` now writes its ℝ casts explicitly.
- **Docstrings.** Helper lemmas now have docstrings, and the two-player docstring is clarified.

Not done (optional): a positive two-player witness, and lemmas that ⊥ and ⊤ of the lattice are the extremal equilibria.

## Step 2: mechanical checks

- **Build:** full `lake build`, 8350 jobs, 0 warnings.
- **Axioms:** `#print axioms` on 13 headline and frozen theorems shows only propext, Classical.choice and Quot.sound.
- **leanchecker:** rc 0 on Games.NashLattice and Audit.Statements.Batch32.
- **nanoda:** 9706 declarations, no typechecker errors. The usual cosmetic pretty-printer error appeared.
- **Blueprint:** `leanblueprint pdf` builds.
