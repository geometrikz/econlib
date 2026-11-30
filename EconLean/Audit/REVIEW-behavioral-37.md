# Review: behavioral round 37 (Kőszegi–Rabin CPE over general money lotteries)

File: `EconLean/Behavioral/CPEGeneral.lean` (extends `Econ.ReferenceDependence`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXVII.lean` (6 theorems).
Blueprint: `thm:beh-kr-cpe-general` in behavioral.tex (after `thm:beh-kr-cpe-risk`).

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: closed form U(F|F) = E[x] − (k/2)E|X − X'| re-derived and matches the
binary case; risk-aversion bound, outcome monotonicity for k ≤ 1 and the two-outcome iff are
true with correct quantifiers and probability-vector hypotheses. MINOR findings, addressed:
1. Citation: the mean-minus-MAD form and sharp threshold also credited to Masatlioglu–Raymond
   (2016); KR cited for dominated choices under strong loss aversion.
2. Header now names both unformalized steps from outcome monotonicity to FOSD (quantile
   coupling, and invariance under splitting a state).
3. Header says η ≥ 0, λ ≥ 1 is KR's domain; only 0 ≤ k ≤ 1 is used.
4. Header says "weakly" (strict version not formalized).
5. Added `cpeU_const` (a sure amount is worth itself).
6. Mean-absolute-difference convention (no factor 1/2) stated.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8248 jobs), no warnings.
- `#print axioms` on 6 library + 6 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: CPEGeneral and BehavioralXXXVII pass.
- leanexport + nanoda: 9547 declarations, no typechecker errors.
