/-
# The Bass diffusion model of new-product adoption

References. F. M. Bass (1969), "A New Product Growth for Model Consumer Durables",
*Management Science* 15(5); M. O. Jackson (2008), *Social and Economic Networks*, §7.1
(cited descriptively; result numbers not checked).

**Setting.** `F t` is the fraction of the population that has adopted by time `t`.
Non-adopters adopt at rate `p > 0` on their own (innovation: advertising, external
influence) plus `q F t` through contact with adopters (imitation, word of mouth, `q ≥ 0`):

    F' = (p + q F) (1 - F),   F 0 = 0.

**Results.**
* `bassF p q t = (1 - e^{-(p+q)t}) / (1 + (q/p) e^{-(p+q)t})` solves it:
  `bassF_zero` and `hasDerivAt_bassF`.
* `bassF_lt_one`, `bassF_nonneg` (for `t ≥ 0`), `bassF_strictMono`: adoption rises
  strictly and stays below everyone; `bassF_tendsto_one`: eventually everyone adopts.
* `den_pos`: the denominator is positive (helper).
* `rate_le`, `rate_peak` (for `q > 0`, as algebra over all real `F`): the adoption rate
  `(p + q F)(1 - F)` is at most `(p + q)^2 / (4q)`, with equality at the level
  `F* = (q - p) / (2q)`; `F*` lies in `[0, 1)` only when `q ≥ p`.
* `bassF_peak_time`: when imitation is at least as strong (`p ≤ q`), the model reaches `F*`
  at `t* = log (q/p) / (p + q)`; `peak_sales`: the adoption speed `F'(t)` is largest at
  `t*` (the sales peak). The inflection-point (`F''`) characterization is not stated.
(Uniqueness of the solution of the differential equation is not formalized here.)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Econ

namespace Bass

open Real Filter Topology

/-- The Bass adoption curve. -/
def bassF (p q t : ℝ) : ℝ :=
  (1 - exp (-(p + q) * t)) / (1 + q / p * exp (-(p + q) * t))

theorem bassF_zero (p q : ℝ) : bassF p q 0 = 0 := by simp [bassF]

theorem den_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    0 < 1 + q / p * exp (-(p + q) * t) := by positivity

/-- **The Bass curve solves the Bass equation.** -/
theorem hasDerivAt_bassF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (bassF p q) ((p + q * bassF p q t) * (1 - bassF p q t)) t := by
  have hE : HasDerivAt (fun t => exp (-(p + q) * t)) (exp (-(p + q) * t) * (-(p + q))) t := by
    have := ((hasDerivAt_id t).const_mul (-(p + q))).exp
    simpa [mul_comm] using this
  have hnum : HasDerivAt (fun t => 1 - exp (-(p + q) * t))
      (-(exp (-(p + q) * t) * (-(p + q)))) t :=
    (hasDerivAt_const t 1).sub hE |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun t => 1 + q / p * exp (-(p + q) * t))
      (q / p * (exp (-(p + q) * t) * (-(p + q)))) t :=
    ((hasDerivAt_const t 1).add (hE.const_mul (q / p))).congr_deriv (by ring)
  have hd := den_pos hp hq t
  have := hnum.div hden hd.ne'
  refine this.congr_deriv ?_
  unfold bassF
  field_simp
  ring

theorem bassF_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (t : ℝ) : bassF p q t < 1 := by
  unfold bassF
  rw [div_lt_one (den_pos hp hq t)]
  have : 0 < exp (-(p + q) * t) := exp_pos _
  have : 0 ≤ q / p * exp (-(p + q) * t) := by positivity
  linarith

theorem bassF_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bassF p q t := by
  unfold bassF
  apply div_nonneg _ (den_pos hp hq t).le
  have : exp (-(p + q) * t) ≤ 1 := by
    rw [exp_le_one_iff]
    nlinarith
  linarith

/-- **Adoption rises strictly.** -/
theorem bassF_strictMono {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : StrictMono (bassF p q) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_bassF hp hq t).deriv]
  have h1 := bassF_lt_one hp hq t
  have h2 : 0 < p + q * bassF p q t := by
    have hd := den_pos hp hq t
    have e : p + q * bassF p q t = (p + q) / (1 + q / p * exp (-(p + q) * t)) := by
      unfold bassF
      field_simp
      ring
    rw [e]
    apply div_pos (by linarith) hd
  exact mul_pos h2 (by linarith)

/-- **Eventually everyone adopts.** -/
theorem bassF_tendsto_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Tendsto (bassF p q) atTop (𝓝 1) := by
  have hE : Tendsto (fun t => exp (-(p + q) * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(p + q) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact tendsto_exp_atBot.comp this
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hE.const_mul (q / p)))
    (by simp : (1 : ℝ) + q / p * 0 ≠ 0)
  rw [show ((1 : ℝ) - 0) / (1 + q / p * 0) = 1 by simp] at this
  exact this.congr fun t => rfl

/-- The adoption rate as a function of the adoption level is at most `(p+q)²/(4q)`. -/
theorem rate_le {p q : ℝ} (hq : 0 < q) (F : ℝ) :
    (p + q * F) * (1 - F) ≤ (p + q) ^ 2 / (4 * q) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * q * F - (q - p))]

/-- The maximal adoption rate is attained at `F* = (q - p) / (2q)`. -/
theorem rate_peak {p q : ℝ} (hq : 0 < q) :
    (p + q * ((q - p) / (2 * q))) * (1 - (q - p) / (2 * q)) = (p + q) ^ 2 / (4 * q) := by
  field_simp
  ring

/-- **Peak sales time**: with `p ≤ q`, adoption reaches `F*` at `t* = log (q/p)/(p+q)`. -/
theorem bassF_peak_time {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    bassF p q (log (q / p) / (p + q)) = (q - p) / (2 * q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hs : 0 < p + q := by linarith
  have he : exp (-(p + q) * (log (q / p) / (p + q))) = p / q := by
    rw [show -(p + q) * (log (q / p) / (p + q)) = -log (q / p) by field_simp, exp_neg,
      exp_log (by positivity)]
    field_simp
  unfold bassF
  rw [he]
  field_simp
  ring

/-- **Peak sales**: with `p ≤ q`, adoption is fastest at `t* = log (q/p)/(p+q)`. -/
theorem peak_sales {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (t : ℝ) :
    deriv (bassF p q) t ≤ deriv (bassF p q) (log (q / p) / (p + q)) := by
  have hq : 0 < q := hp.trans_le hpq
  rw [(hasDerivAt_bassF hp hq.le t).deriv, (hasDerivAt_bassF hp hq.le _).deriv,
    bassF_peak_time hp hpq, rate_peak hq]
  exact rate_le hq _

end Bass

end Econ
