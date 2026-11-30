/-
# Efficient use of information and higher-order reasoning in the beauty contest (bridge B8)

Builds on `Macro/Information/MorrisShin` (Morris and Shin 2002): agents best
respond `a_i = (1 − r) E_i θ + r E_i ā`, public precision `α`, private
precision `β`, linear equilibrium weight `κ = α/(α + β(1 − r))` on the public
signal, social loss `E(a_i − θ)² = κ²/α + (1 − κ)²/β` (`lossOf`).

**Results.**
* `lossOf_eq_sq`: the loss is `(α+β)/(αβ) · (κ − α/(α+β))² + 1/(α+β)`.
  Hence (`lossOf_ge`, `lossOf_eq_min_iff`) under Morris–Shin's welfare
  criterion the efficient use of information, among linear strategies
  `κ y + (1 − κ) x_i`, is the Bayesian weight `α/(α+β)`, with loss
  `1/(α+β)` (`lossOf_bayes`), and (`efficient_anti_alpha`,
  `efficient_anti_beta`) under efficient use more precise public or private
  information always lowers the loss (Angeletos and Pavan 2007,
  Econometrica 75(4)).
* `loss_decomp`, `loss_gt_efficient_iff`: the equilibrium loss is the
  efficient loss plus a misallocation term `(α+β)/(αβ) (κ − α/(α+β))²`,
  so under Morris–Shin welfare the equilibrium is inefficient iff `r ≠ 0`;
  `public_info_harmful_imp`: public information can be locally harmful only
  when `r > 1/2` (cf. Svensson 2006, AER 96(1)), in particular only when the
  equilibrium is inefficient.
* `kappa_strictMonoOn`, `kappa_lt_kappa_iff`: the equilibrium weight on public
  information increases strictly with the coordination motive `r < 1`. With
  a socially optimal degree of coordination `r*` (Angeletos–Pavan), agents
  over-react to public information relative to the weight `κ(r*)` iff
  `r > r*`; Morris–Shin's welfare criterion is the case `r* = 0`. That
  `κ(r*)` is the efficient weight in Angeletos–Pavan's general economy is
  their result, not proved here: the formal content is only monotonicity of
  `κ` in `r`.
* Higher-order reasoning (`levelW`, a level-`k` reduced form as in
  `Bridges/Behavioral/BoundedGE`; the Morris–Shin higher-order-expectations
  expansion cut at finite order, cf. Allen, Morris and Shin 2006): level 0
  uses the Bayesian weight, ignoring others; level `k+1` best responds to
  level `k` (`bestResp`); everyone reasons at the same level.
  `levelW_sub_kappa`: `κ_k − κ = (r β/(α+β))^k (α/(α+β) − κ)`, so
  (`tendsto_levelW`) for `|r| < 1` higher-order reasoning converges to the
  equilibrium weight (`|r| < 1` is sufficient, not necessary: the slope
  condition is `|r| β < α + β`). `levelW_mono`, `levelW_le_kappa`: with `0 ≤ r < 1`
  the weights rise toward `κ`, and (`lossOf_levelW_mono`) the social loss
  rises with every level of reasoning, strictly when `0 < r < 1`
  (`levelW_strictMono`, `lossOf_levelW_strictMono`). This is largely built
  in: level 0 is the efficient weight under Morris–Shin welfare, so every
  move toward the equilibrium costs welfare. It relies on Morris–Shin
  welfare (`r* = 0`), `r ≥ 0` and a common level; with `r* > 0`
  (Angeletos–Pavan) or other level-0 choices it can fail.

**Scope.** Morris–Shin's quadratic economy with diffuse prior and linear
strategies; welfare is `−E(a_i − θ)²`. The general Angeletos–Pavan economy
(payoff externalities, dispersion and volatility weights) is not formalized.
The level-`k` sequence is the linear reduced form "best respond to the
previous level's linear strategy".
-/
module

public import EconLean.Macro.Information.MorrisShin
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace MorrisShin

open Filter Topology Set

variable {r α β : ℝ}

/-- **The loss as a completed square** around the Bayesian weight. -/
theorem lossOf_eq_sq (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) :
    lossOf α β κ = (α + β) / (α * β) * (κ - α / (α + β)) ^ 2 + 1 / (α + β) := by
  have h1 : 0 < α + β := by linarith
  unfold lossOf
  field_simp
  ring

/-- **Efficient use is Bayesian**: every weight has loss at least `1/(α+β)`. -/
theorem lossOf_ge (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) : 1 / (α + β) ≤ lossOf α β κ := by
  rw [lossOf_eq_sq hα hβ]
  have : 0 ≤ (α + β) / (α * β) * (κ - α / (α + β)) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (mul_pos hα hβ).le) (sq_nonneg _)
  linarith

/-- The minimum loss `1/(α+β)` is attained exactly at the Bayesian weight. -/
theorem lossOf_eq_min_iff (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) :
    lossOf α β κ = 1 / (α + β) ↔ κ = α / (α + β) := by
  rw [lossOf_eq_sq hα hβ]
  have hc : 0 < (α + β) / (α * β) := div_pos (by linarith) (mul_pos hα hβ)
  constructor
  · intro h
    have : (α + β) / (α * β) * (κ - α / (α + β)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hc.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  · intro h
    rw [h, sub_self]
    ring

/-- The loss at the Bayesian weight is `1/(α+β)`. -/
theorem lossOf_bayes (hα : 0 < α) (hβ : 0 < β) : lossOf α β (α / (α + β)) = 1 / (α + β) :=
  (lossOf_eq_min_iff hα hβ _).2 rfl

/-- **Under efficient use, public information always helps**: the loss at the
Bayesian weight falls strictly with public precision. -/
theorem efficient_anti_alpha (hα : 0 < α) (hβ : 0 < β) {α' : ℝ} (h : α < α') :
    lossOf α' β (α' / (α' + β)) < lossOf α β (α / (α + β)) := by
  rw [lossOf_bayes hα hβ, lossOf_bayes (by linarith) hβ]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **Under efficient use, private information always helps.** -/
theorem efficient_anti_beta (hα : 0 < α) (hβ : 0 < β) {β' : ℝ} (h : β < β') :
    lossOf α β' (α / (α + β')) < lossOf α β (α / (α + β)) := by
  rw [lossOf_bayes hα hβ, lossOf_bayes hα (by linarith)]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- **Decomposition**: equilibrium loss = efficient loss + misallocation. -/
theorem loss_decomp (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    loss r α β = 1 / (α + β) + (α + β) / (α * β) * (kappa r α β - α / (α + β)) ^ 2 := by
  rw [← loss_eq hr hα hβ, lossOf_eq_sq hα hβ]
  ring

/-- **Public information is locally harmful only when `r > 1/2`.** -/
theorem public_info_harmful_imp (hr : r < 1) (hα : 0 < α) (hβ : 0 < β)
    (h : 0 < deriv (fun a => loss r a β) α) : 1 / 2 < r := by
  rw [public_info_harmful_iff hr hα hβ] at h
  have h1 : 0 < β * (1 - r) := mul_pos hβ (by linarith)
  by_contra hc
  have hc' : r ≤ 1 / 2 := le_of_not_gt hc
  have : β * (1 - r) * (2 * r - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
  linarith

/-- The equilibrium weight equals the Bayesian weight iff `r = 0`. -/
theorem kappa_eq_bayes_iff (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    kappa r α β = α / (α + β) ↔ r = 0 := by
  have h1 : 0 < α + β := by linarith
  have h2 : 0 < α + β * (1 - r) := by nlinarith
  unfold kappa
  rw [div_eq_div_iff h2.ne' h1.ne']
  constructor
  · intro h
    have : α * (β * r) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hα.ne'
    · exact (mul_eq_zero.1 h0).resolve_left hβ.ne'
  · rintro rfl
    ring

/-- **Under Morris–Shin welfare, the equilibrium is inefficient iff there is a
coordination motive.** -/
theorem loss_gt_efficient_iff (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    1 / (α + β) < loss r α β ↔ r ≠ 0 := by
  rw [← loss_eq hr hα hβ, ne_eq, ← kappa_eq_bayes_iff hr hα hβ, ← lossOf_eq_min_iff hα hβ]
  exact ⟨fun h e => by linarith, fun h => lt_of_le_of_ne (lossOf_ge hα hβ _) fun e => h e.symm⟩

/-- The equilibrium weight on public information increases strictly with the
coordination motive. -/
theorem kappa_strictMonoOn (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun r => kappa r α β) (Iio 1) := by
  intro a ha b hb hab
  have ha' : 0 < α + β * (1 - a) := by have := mem_Iio.1 ha; nlinarith
  have hb' : 0 < α + β * (1 - b) := by have := mem_Iio.1 hb; nlinarith
  simp only [kappa]
  exact div_lt_div_of_pos_left hα hb' (by nlinarith)

/-- The equilibrium weight exceeds `κ(r*)` iff `r > r*` (monotonicity of `κ`
in `r`; reading `r*` as Angeletos–Pavan's socially optimal degree of
coordination is interpretation, not proved here). -/
theorem kappa_lt_kappa_iff (hα : 0 < α) (hβ : 0 < β) {rs : ℝ} (hrs : rs < 1) (hr : r < 1) :
    kappa rs α β < kappa r α β ↔ rs < r :=
  (kappa_strictMonoOn hα hβ).lt_iff_lt hrs hr

/-- Best response of an agent to others using weight `κ` on the public signal. -/
def bestResp (r α β κ : ℝ) : ℝ := (1 - r * κ) * (α / (α + β)) + r * κ

/-- Equilibrium weights are the fixed points of the best response. -/
theorem isEqWeight_iff_bestResp {κ : ℝ} : IsEqWeight r α β κ ↔ bestResp r α β κ = κ := Iff.rfl

/-- Level-`k` weights: level 0 uses the Bayesian weight; level `k+1` best
responds to level `k`. -/
def levelW (r α β : ℝ) : ℕ → ℝ
  | 0 => α / (α + β)
  | k + 1 => bestResp r α β (levelW r α β k)

theorem levelW_zero : levelW r α β 0 = α / (α + β) := rfl

theorem levelW_succ (k : ℕ) : levelW r α β (k + 1) = bestResp r α β (levelW r α β k) := rfl

/-- The best response is affine with slope `r β/(α+β)`. -/
theorem bestResp_sub (hα : 0 < α) (hβ : 0 < β) (κ κ' : ℝ) :
    bestResp r α β κ - bestResp r α β κ' = r * (β / (α + β)) * (κ - κ') := by
  have h1 : 0 < α + β := by linarith
  unfold bestResp
  field_simp
  ring

/-- **Level-`k` error formula.** -/
theorem levelW_sub_kappa (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    ∀ k, levelW r α β k - kappa r α β = (r * (β / (α + β))) ^ k * (α / (α + β) - kappa r α β)
  | 0 => by simp [levelW]
  | k + 1 => by
    have hfix : bestResp r α β (kappa r α β) = kappa r α β :=
      (isEqWeight_iff hr hα hβ _).2 rfl
    rw [levelW_succ, ← hfix, bestResp_sub hα hβ, hfix, levelW_sub_kappa hr hα hβ k]
    ring

/-- **Higher-order reasoning converges to the equilibrium** for `|r| < 1`. -/
theorem tendsto_levelW (hr0 : -1 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (levelW r α β) atTop (𝓝 (kappa r α β)) := by
  have h1 : 0 < α + β := by linarith
  have hq0 : 0 < β / (α + β) := div_pos hβ h1
  have hq1 : β / (α + β) < 1 := (div_lt_one h1).2 (by linarith)
  have habs : |r * (β / (α + β))| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    have : |r| < 1 := abs_lt.2 ⟨hr0, hr⟩
    calc |r| * (β / (α + β)) ≤ 1 * (β / (α + β)) :=
          mul_le_mul_of_nonneg_right this.le hq0.le
      _ < 1 := by linarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const
    (α / (α + β) - kappa r α β)).add_const (kappa r α β)
  rw [zero_mul, zero_add] at h
  refine h.congr fun k => ?_
  rw [← levelW_sub_kappa hr hα hβ k]
  ring

/-- With `0 ≤ r < 1`, level-`k` weights lie between the Bayesian weight and
the equilibrium weight. -/
theorem levelW_le_kappa (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    α / (α + β) ≤ levelW r α β k ∧ levelW r α β k ≤ kappa r α β := by
  have h1 : 0 < α + β := by linarith
  have hq : 0 ≤ r * (β / (α + β)) := mul_nonneg hr0 (div_pos hβ h1).le
  have hq1 : r * (β / (α + β)) ≤ 1 := by
    have : β / (α + β) ≤ 1 := (div_le_one h1).2 (by linarith)
    nlinarith
  have hp0 : 0 ≤ (r * (β / (α + β))) ^ k := pow_nonneg hq k
  have hp1 : (r * (β / (α + β))) ^ k ≤ 1 := pow_le_one₀ hq hq1
  have hb := kappa_ge_bayes hr0 hr hα hβ
  have e := levelW_sub_kappa hr hα hβ k
  constructor <;> nlinarith

/-- With `0 ≤ r < 1`, level-`k` weights rise with `k`. -/
theorem levelW_mono (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    levelW r α β k ≤ levelW r α β (k + 1) := by
  have h1 : 0 < α + β := by linarith
  have hq : 0 ≤ r * (β / (α + β)) := mul_nonneg hr0 (div_pos hβ h1).le
  have hq1 : r * (β / (α + β)) ≤ 1 := by
    have : β / (α + β) ≤ 1 := (div_le_one h1).2 (by linarith)
    nlinarith
  have hb := kappa_ge_bayes hr0 hr hα hβ
  have e := levelW_sub_kappa hr hα hβ k
  have e' := levelW_sub_kappa hr hα hβ (k + 1)
  have hpow : (r * (β / (α + β))) ^ (k + 1) ≤ (r * (β / (α + β))) ^ k :=
    pow_le_pow_of_le_one hq hq1 (Nat.le_succ k)
  nlinarith

/-- **Deeper reasoning lowers welfare in the beauty contest** (under
Morris–Shin welfare, with level 0 at the efficient weight and everyone
reasoning at the same level). With `0 ≤ r < 1`,
the social loss weakly rises with every level of reasoning. -/
theorem lossOf_levelW_mono (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    lossOf α β (levelW r α β k) ≤ lossOf α β (levelW r α β (k + 1)) := by
  rw [lossOf_eq_sq hα hβ, lossOf_eq_sq hα hβ]
  have hc : 0 ≤ (α + β) / (α * β) := (div_pos (by linarith) (mul_pos hα hβ)).le
  have h0 := (levelW_le_kappa hr0 hr hα hβ k).1
  have hm := levelW_mono hr0 hr hα hβ k
  have : (levelW r α β k - α / (α + β)) ^ 2 ≤ (levelW r α β (k + 1) - α / (α + β)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- With `0 < r < 1`, level-`k` weights rise strictly with `k`. -/
theorem levelW_strictMono (hr0 : 0 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    levelW r α β k < levelW r α β (k + 1) := by
  have h1 : 0 < α + β := by linarith
  have hq0 : 0 < β / (α + β) := div_pos hβ h1
  have hq1 : β / (α + β) < 1 := (div_lt_one h1).2 (by linarith)
  have hc0 : 0 < r * (β / (α + β)) := mul_pos hr0 hq0
  have hc1 : r * (β / (α + β)) < 1 := by nlinarith
  have hb : α / (α + β) < kappa r α β :=
    lt_of_le_of_ne (kappa_ge_bayes hr0.le hr hα hβ)
      fun e => hr0.ne' ((kappa_eq_bayes_iff hr hα hβ).1 e.symm)
  have e := levelW_sub_kappa hr hα hβ k
  have e' := levelW_sub_kappa hr hα hβ (k + 1)
  have hp : 0 < (r * (β / (α + β))) ^ k := pow_pos hc0 k
  rw [pow_succ] at e'
  have : levelW r α β (k + 1) - levelW r α β k =
      (r * (β / (α + β))) ^ k * (1 - r * (β / (α + β))) * (kappa r α β - α / (α + β)) := by
    linear_combination e' - e
  have hpos : 0 < (r * (β / (α + β))) ^ k * (1 - r * (β / (α + β))) * (kappa r α β - α / (α + β)) :=
    mul_pos (mul_pos hp (by linarith)) (by linarith)
  linarith

/-- With `0 < r < 1`, the social loss rises strictly with every level of
reasoning (Morris–Shin welfare, level 0 at the efficient weight). -/
theorem lossOf_levelW_strictMono (hr0 : 0 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    lossOf α β (levelW r α β k) < lossOf α β (levelW r α β (k + 1)) := by
  rw [lossOf_eq_sq hα hβ, lossOf_eq_sq hα hβ]
  have hc : 0 < (α + β) / (α * β) := div_pos (by linarith) (mul_pos hα hβ)
  have h0 := (levelW_le_kappa hr0.le hr hα hβ k).1
  have hm := levelW_strictMono hr0 hr hα hβ k
  have : (levelW r α β k - α / (α + β)) ^ 2 < (levelW r α β (k + 1) - α / (α + β)) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  nlinarith

end MorrisShin
end Econ
