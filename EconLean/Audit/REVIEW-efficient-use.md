# Review: efficient use of information and higher-order reasoning (Bridges/Information/EfficientUse)

Disposition: two context-isolated adversarial rounds; no statement WRONG. Round 1 (pass with nits): fixed the Angeletos–Pavan citation (Econometrica 2007); restated efficient_anti_alpha/beta with lossOf at the Bayesian weight (added lossOf_bayes); added loss_decomp (equilibrium loss = efficient loss + misallocation) and public_info_harmful_imp (harm requires r > 1/2); added strict versions levelW_strictMono and lossOf_levelW_strictMono; qualified "deeper reasoning lowers welfare" (built in by level 0 = efficient weight; Morris–Shin welfare, r ≥ 0, common level); toned down the r* reading; pinned IsEqWeight. Round 2 (pass with nits): all 23 theorems verified true and non-vacuous, frozen file matches; applied docstring nits (Svensson citation moved to the harmfulness result, common-level assumption, convergence condition sufficient only).

Reverifiers: #print axioms standard only (26 frozen); leanchecker exit 0; nanoda clean (17616 decls). Blueprint sec:efficient_use builds, 0 undefined references, 25 \lean names checked. Full build 8562 jobs, warning-free.

## Round 1
# Referee report: EfficientUse.lean (bridge B8)

**Verdict: PASS WITH NITS.** I checked all 18 public statements by hand against the definitions in
MorrisShin-context.lean. They are true, none of them is vacuous, the quantifiers are right, and
the hypotheses can all be satisfied together. The economics holds up:
- Completed square: `κ²/α + (1-κ)²/β = (α+β)/(αβ)·(κ - α/(α+β))² + 1/(α+β)`, so the minimiser is the Bayesian weight with loss `1/(α+β)`.
- `bestResp` is the y-coefficient of `(1-r)E_iθ + r E_i[κy + (1-κ)x_j]`. It is affine with slope `rβ/(α+β)`, and its fixed point is `kappa`.
- The level-k sequence moves monotonically from the Bayesian weight up to `kappa` when `0 ≤ r < 1`.

The problems are in the headers and docstrings (claims stronger than the theorems), one wrong citation, and two
weak statements. None of them is blocking.

## Findings

1. **Wrong citation (should-fix).** The header cites "Angeletos and Pavan 2007, AER P&P / Econometrica".
   The AER P&P paper is from **2004**: "Transparency of Information and Coordination in Economies with
   Investment Complementarities", AER 94(2): 91-98. That paper is about the value of transparency with
   investment complementarities, not about efficient use. The source for the efficient-use result is
   Angeletos and Pavan (2007), "Efficient Use of Information and Social Value of Information",
   *Econometrica* 75(4): 1103-1142.
   *Fix:* cite the 2007 Econometrica paper as the source for efficient use and the result that
   public information is harmful only when used inefficiently. Cite the 2004 P&P paper only for
   related context, with its correct year and title.

2. **The "under efficient use" theorems say nothing about use (should-fix).** `efficientLoss_anti_alpha` and
   `efficientLoss_anti_beta` only state `1/(α'+β) < 1/(α+β)`, which is arithmetic. They mention no
   weight and no `lossOf`. A reader has to combine them with `lossOf_eq_min_iff` to get the claim.
   *Fix:* restate them as
   `lossOf α' β (α'/(α'+β)) < lossOf α β (α/(α+β))`, and the same with β changed.

3. **"Public info harmful only through inefficient use" has no theorem behind it (should-fix).** The header
   states it as a result. What is proved is only that the efficient loss falls with α. The contrapositive
   (if the equilibrium loss rises with α, then the equilibrium is inefficient) is never stated.
   *Fix:* add `0 < deriv (fun a => loss r a β) α → r ≠ 0`. It follows from
   `public_info_harmful_iff` plus `α > 0`, and the stronger conclusion `r > 1/2` also holds.
   Optionally add the decomposition `loss r α β = 1/(α+β) + (α+β)/(αβ)·(kappa r α β - α/(α+β))²`
   from `loss_eq` and `lossOf_eq_sq`, which shows the loss is efficient loss plus a misallocation term.
   The characterisation itself is correct for Morris–Shin welfare: when use is efficient (r* = 0, so r = 0),
   loss is `1/(α+β)` and falls in both precisions. This matches the AP (2007) corollary.

4. **"Social loss rises with every level" is only weak monotonicity (should-fix).** `lossOf_levelW_mono` proves `≤`.
   The header says the loss "rises with every level", and the docstring says "lowers welfare". With r = 0
   every level has the same loss. With `0 < r < 1` the increase is strict, but that is not proved.
   *Fix:* add a strict version for `0 < r < 1`, using
   `levelW_sub_kappa` and `α/(α+β) < kappa`. Or reword the claim as "never falls".

5. **"Deeper reasoning lowers welfare" is partly built in by the model choice (should-fix, docstring).** Level 0 is
   set to the efficient weight `α/(α+β)`. Under MS welfare, any move away from level 0 therefore cannot help, so
   the result follows almost directly from that choice. It also depends on three further conditions that the
   theorem's docstring does not state:
   - the Morris–Shin welfare criterion (r* = 0). In AP's general economy with `0 < r* < r`, welfare is
     not monotone across levels, and with `r* ≥ r` deeper reasoning helps;
   - strategic complementarity (`r ≥ 0`). With `r < 0` the slope is negative and the weights oscillate
     around `kappa`;
   - a population that all reasons at the same level k (no level mixture or cognitive hierarchy).
   With Nagel-style anchors the direction can change. Examples are a level 0 that plays the public signal
   (κ0 = 1, which is above `kappa`) or the prior mean.
   *Fix:* state these conditions in the docstring of `lossOf_levelW_mono` and in the header bullet.

6. **The level-k reduced form is sensible; say so precisely (nit).** With level 0 = `E_iθ` and level k+1 best
   responding to level k, the level-k action is the Morris–Shin higher-order-expectations expansion cut
   off at order k+1:
   `(1-r)Σ_{j<k} r^j E^{j+1}θ + r^k E^{k+1}θ`.
   This fits Allen–Morris–Shin (2006) better than Nagel (1995), whose level 0 is random play.
   *Fix:* note this in the header and cite AMS (2006) and Nagel (1995) accurately. Currently the header
   only points to `BoundedGE`.

7. **The r* interpretation is honest, but the theorem's docstring oversells it (nit).** The header correctly says
   that `κ(r*)` being efficient in AP's economy is "not proved here". It is also correct that MS welfare
   corresponds to r* = 0, because the beauty-contest term is zero-sum. However, `kappa_lt_kappa_iff` is just
   `kappa_strictMonoOn` restated for an arbitrary `rs < 1`, and its docstring ("over-reaction relative to a
   socially optimal degree of coordination") reads as an AP result.
   *Fix:* add "(assuming, per AP 2007, that κ(r*) is the efficient weight)" to the docstring.

8. **The convergence condition is stronger than needed (nit).** `tendsto_levelW` assumes `-1 < r`. The actual
   condition is `|r|β < α+β`, which is weaker. The statement is true as written, but the header phrase "for |r| < 1" should
   read as sufficient, not necessary.
   *Fix:* either weaken the hypothesis to `-(α+β)/β < r` or say "for instance".

9. **The equilibrium inefficiency result is relative to MS welfare (nit).** `loss_gt_efficient_iff` ("inefficient iff
   r ≠ 0") is correct, and it also covers `r < 0`, where agents under-react. Under AP welfare the
   condition would be r ≠ r*.
   *Fix:* add "under the MS criterion" to that header bullet.

10. **The efficiency benchmark is limited to linear strategies with weights summing to one (nit).** `lossOf_ge`
    ranges over strategies `κy + (1-κ)x`. Under a diffuse prior this is harmless, because the
    optimum `E_iθ` lies in that class and other linear strategies are biased. Still, "efficient use" in the
    module means "best weight" and not "best measurable strategy".
    *Fix:* say this in the Scope section.

11. **Svensson (2006) is missing (nit).** The header discusses public information being harmful but does not
    cite Svensson's point that the harmful region needs `r > 1/2` and very imprecise public information.
    That point is exactly the content of finding 3.
    *Fix:* cite it alongside the `r > 1/2` corollary.

## Frozen.lean check

- All 18 public theorems appear in Frozen.lean with identical statements: names, hypotheses, binders
  and conclusions all match. I checked them line by line.
- The definitions are pinned:
  - `bestResp` by `rfl`;
  - `lossOf`, `kappa` and `loss` by `rfl`;
  - `levelW` by `levelW_zero` and `levelW_succ`, which fix it uniquely;
  - `IsEqWeight` only indirectly, through `isEqWeight_iff_bestResp` together with the `bestResp` pin.
    That is adequate, but a direct
    `IsEqWeight r α β κ ↔ (1 - r*κ)*(α/(α+β)) + r*κ = κ := Iff.rfl` would be cleaner (nit).
- Nit: the Frozen.lean header claims its statements were "copied verbatim after the context-isolated adversarial review" and points
  to `Audit/REVIEW-efficient-use.md` as the record. Make sure that record exists and that it reflects the fixes above.
- When the theorems in findings 2-4 are added or strengthened, also add frozen copies of them.

## Round 2
# Referee report, round 2: EfficientUse.lean (bridge B8)

**Verdict: PASS WITH NITS.** I checked all 23 public theorems by hand against the definitions in
MorrisShin-context.lean. All 23 are true. None is vacuous: every hypothesis set can be satisfied,
for example with α = β = 1 and r = 1/2. The quantifiers are right, and no hypothesis contradicts another.
Every round-1 should-fix item has been addressed. What remains are wording and citation nits.

## Verification of new and changed statements
- `efficient_anti_alpha` / `_beta`: by `lossOf_bayes`, both sides reduce to `1/(α'+β) < 1/(α+β)`. They are true, and they now state the claim about the Bayesian weight directly.
- `loss_decomp`: follows from `loss_eq` and `lossOf_eq_sq` at `kappa`. It is true for `r < 1`, because then `α+β(1−r) > 0`.
- `public_info_harmful_imp`: `public_info_harmful_iff` gives `0 < α < β(1−r)(2r−1)`. With `β > 0` and `1−r > 0`, this forces `2r−1 > 0`, so `r > 1/2`. True. The hypothesis is satisfiable (`harmful_region_nonempty`: r = 3/4, α = 1, β = 16), so the theorem is not vacuous.
- `levelW_strictMono`: write `q = rβ/(α+β)`, which lies in (0,1). The step is `levelW(k+1) − levelW(k) = q^k (q−1)(α/(α+β) − κ)`. The bracket is strictly negative when r > 0, so the step is strictly positive. True.
- `lossOf_levelW_strictMono`: `lossOf` is strictly increasing on `[α/(α+β), ∞)` (completed square), and `levelW_le_kappa` keeps every level in that range. True.
- `kappa_eq_bayes_iff`, `loss_gt_efficient_iff`, `kappa_lt_kappa_iff`, `tendsto_levelW` and `bestResp_sub` are unchanged and still true. `tendsto_levelW` holds because `|q| < β/(α+β) < 1`.
- The level-k reading is correct: level k is the higher-order-expectations expansion `(1−r)Σ_{j<k} r^j E^{j+1}θ + r^k E^{k+1}θ`.

## Status of round-1 findings
1 citation: resolved (AP 2007 Econometrica 75(4); the 2004 P&P paper is gone). 2: resolved. 3: resolved
(`loss_decomp` and `public_info_harmful_imp` added; see N1). 4: resolved (strict versions added).
5: mostly resolved. The header lists r* = 0, r ≥ 0, common level and the level-0 choice. The theorem
docstring omits "common level" and "r ≥ 0 complementarity" (N3). 6: resolved (AMS 2006 cited, Nagel dropped).
7: resolved. 8: not addressed (N4). 9: resolved. 10: resolved (the header says "among linear strategies").
11: partly resolved. Svensson is cited, but in the wrong place (N2). Frozen nit (IsEqWeight pin): resolved.

## Findings
N1. **"i.e. only through the misallocation term" does not follow from the theorem (nit).** `public_info_harmful_imp`
proves `r > 1/2`. That is a stronger fact, and it is not the same as the "through misallocation" reading.
The decomposition argument would be that `d/dα[1/(α+β)] < 0`, so harm requires the derivative of the
misallocation term to be positive. That argument is never formalised.
*Fix:* reword to "in particular only when the equilibrium is inefficient (r ≠ 0, `loss_gt_efficient_iff`)".
Alternatively, add `0 < deriv (loss r · β) α → 1/(α+β) < loss r α β` as the literal AP-style contrapositive.

N2. **Svensson (2006) is attached to the wrong claim (nit).** The header cites "see also Svensson 2006, AER" for
"under efficient use more information always lowers the loss". Svensson's comment, "Social Value of Public
Information: Comment: Morris and Shin (2002) Is Actually Pro-Transparency, Not Con" (AER 96(1): 448–452),
is about the harmful region: it needs `r > 1/2` and very imprecise public information.
*Fix:* move the citation to the `public_info_harmful_imp` bullet. Optionally add the Svensson corollary
`α < β/8`, which holds because `(1−r)(2r−1) ≤ 1/8`. It is a one-line consequence and the quantitative core of his point.

N3. **The `lossOf_levelW_mono` docstring headline still reads as unconditional (nit).** "Deeper reasoning lowers welfare
in the beauty contest" names MS welfare and the level-0 choice, but it omits the common-level assumption and
the role of `r ≥ 0`. The `r ≥ 0` assumption is in the hypotheses, but it is not flagged as the complementarity
assumption. With `r < 0` the weights oscillate around κ, although the loss still rises, so `r ≥ 0` is
sufficient rather than essential to the loss claim. In this weak version, the loss is constant at r = 0.
*Fix:* add "when everyone reasons at the same level". Consider dropping "lowers" from the weak version
in favour of "never raises welfare".

N4. **`tendsto_levelW`: "|r| < 1" is sufficient, not necessary (nit, carried over from R1-8).** Convergence holds
whenever `|r|β < α+β`, that is, whenever `−(α+β)/β < r < 1`.
*Fix:* write "e.g. for |r| < 1" in the header and the docstring, or weaken the hypothesis.

N5. **The Frozen.lean audit-record pointer is unverified (nit, carried over).** The header cites `Audit/REVIEW-efficient-use.md`
as the record of the adversarial review. No such file is in the review bundle.
*Fix:* commit the record, with rounds 1 and 2, at that path, or change the pointer.

## Frozen.lean check
I compared statements mechanically after normalising whitespace. All 23 public theorems
(including `loss_decomp`, `public_info_harmful_imp`, `levelW_strictMono` and `lossOf_levelW_strictMono`)
appear as `frozen_effu_*` with identical binders, hypotheses and conclusions. Each one is closed by the library
theorem with its arguments in the correct order. The definitions are pinned: `bestResp`, `IsEqWeight`, `lossOf`,
`kappa` and `loss` by `rfl` or `Iff.rfl`, and `levelW` uniquely by `levelW_zero` and `levelW_succ`. No public
theorem is missing.
