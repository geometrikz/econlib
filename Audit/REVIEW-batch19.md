# Review record: batch 19 (monotone comparative statics)

Files: `EconLean/Foundations/MonotoneCS.lean` (new), `EconLean/Games/SupermodularCS.lean` (new),
`EconLean/Audit/Statements/Batch19.lean` (frozen statements). Blueprint: `foundations.tex`
(new section "Monotone comparative statics": def:single-crossing, thm:id-sc, thm:milgrom-shannon) and
`games.tex` (thm:supermodular-cs).

## Check 1: context-isolated adversarial statement review (2 rounds, proofs stripped)

Round 1: no Major. Fixes applied:
- `milgrom_shannon` docstring now says it is MS 1994 Thm. 4 specialized to a fixed finite choice set (Thm. 4 is
  monotonicity in `(t, S)` jointly; rising `S` not formalized).
- `singleCrossing_of_increasingDiff` attributed to Milgrom–Shannon 1994 (cf. Topkis 1978), not Topkis.
- SupermodularCS header caveat rewritten: strategic complements needed only at `τ'` (greatest) or `τ` (least).
- `greatest_nash_mono` / `least_nash_mono` weakened to the single-index complements hypothesis.
- Witness docstrings: `x * t`; "strictly weaker" justified by both lemmas; coordBonus wording softened.
- Remarks added: `T` is only preordered; MS single-crossing-in-parameter weakening not formalized.

Round 2 (fresh agent): no Major. Fixes applied:
- Citation "Topkis (1979)" for the parametric result replaced by Lippman–Mamer–McCardle 1987, Sobel 1988,
  Topkis 1998 Ch. 4 (plus Milgrom–Roberts 1990 Thm. 6).
- Added `exists_monotone_greatest_nash` / `exists_monotone_least_nash`: with complements at every `τ`, the
  greatest / least equilibrium is a monotone function of `τ` (the statement shape of MR Thm. 6).
- Not done (nits): per-pair `HasParamComplements`; witness applying the mono theorem with strict rise; a
  witness where failure of single crossing makes the argmax fall.

## Check 2: machine checks

- Full `lake build`: 8134 jobs, warning-free.
- `#print axioms` on all 14 headline theorems and 6 frozen statements: only `propext`, `Classical.choice`,
  `Quot.sound`.
- `leanchecker` on MonotoneCS, SupermodularCS, Audit.Statements.Batch19: exit 0.
- nanoda on the exported closure of the 20 names: 8,998 declarations, no typechecker errors (the usual
  cosmetic "Unable to print axioms" pretty-printer message).
- `leanblueprint pdf`: builds.
