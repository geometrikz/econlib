# Independent statement review, batch 21 (context-isolated agent)

Verdict: correct and non-vacuous; every number verified by hand; all nine hypotheses of hc0Var_consistent
discharged; blueprint matches. Interpretation: saturated two-group model, intercept = mean of z=0 group where
ε ≡ 0, so robust Avar 0 is correct; classical formula wrong for intercept/covariance.
Nits: degenerate group (Var(ε|z=0)=0, Ω rank 1) — optional alternative with Var(ε|z)=1+z; only β=0 used
(no loss); conditional-moment claims only in docstrings (now marked informal); σ²Q⁻¹ conjunct is arithmetic;
stale caveat in HC0Consistency (cross-reference added).
