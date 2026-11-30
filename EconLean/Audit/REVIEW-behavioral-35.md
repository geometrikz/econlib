# Review: behavioral round 35 (Kőszegi–Rabin 2007 risk attitudes under CPE)

File: `EconLean/Behavioral/CPERiskAttitudes.lean` (extends `Econ.ReferenceDependence`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXV.lean` (7 theorems).
Blueprint: `thm:beh-kr-cpe-risk` in behavioral.tex (before "Temptation").

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: CPE value formula matches KR's U(F|F) for binary lotteries; first-order
risk aversion threshold and scale invariance checked; FOSD iff direction and hypotheses
(η ≥ 0, λ ≥ 1, L < H needed and present) checked; example values (−1/8 < 0) checked;
binary restriction disclosed. MINOR findings, addressed:
1. Proposition/section numbers could not be confirmed: citations made descriptive.
2. Header now says favorable bets (g > ℓ) are permitted by the threshold when
   η(λ−1) > 2(g−ℓ)/(g+ℓ).
3. Header notes the violation range is nonempty when k > 1.
4. `p(1 − p)` described as the probability of a pairwise loss.
5. (unused hℓ in `cpe_accepts_of_eta_zero`: harmless, kept.)

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8200 jobs), no warnings.
- `#print axioms` on 7 library + 7 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: CPERiskAttitudes and BehavioralXXXV pass.
- leanexport + nanoda: 9115 declarations, no typechecker errors.
