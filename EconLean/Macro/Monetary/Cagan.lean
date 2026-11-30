/-
# The Cagan model of hyperinflation (perfect foresight)

Cagan (1956), "The Monetary Dynamics of Hyperinflation" (money-demand
specification; Cagan used adaptive expectations); Sargent and Wallace
(1973), "Rational Expectations and the Dynamics of Hyperinflation", IER
(the perfect-foresight / rational-expectations version used here);
Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, ch. 2 and 26;
Obstfeld and Rogoff, *Foundations*, §8.2.

**Setting.** Log money demand `m_t − p_t = −α(p_{t+1} − p_t)` with
semi-elasticity `α > 0` (the money-demand constant is normalized to 0) and
perfect foresight (`IsEq`). Equivalently `p_t = (1 − λ) m_t + λ p_{t+1}`
with discount factor `λ = α/(1 + α) ∈ (0, 1)`.

**Results.**
* `iterate`: `p_t = (1 − λ) Σ_{k<n} λ^k m_{t+k} + λ^n p_{t+n}`.
* `hasSum_forward`: if the discounted money sum converges and the
  no-bubble (transversality) condition `λ^n p_{t+n} → 0` holds, the price
  level is the discounted sum of current and future money,
  `p_t = (1 − λ) Σ_k λ^k m_{t+k}`; `unique_tv`: such an equilibrium is
  unique; `hasSum_forward_bounded`: bounded paths satisfy both conditions.
* `constant_growth`, `constant_growth_fundamental`: with
  `m_t = m_0 + μt`, `p_t = m_t + αμ` is an equilibrium and **is** the
  forward (fundamental) solution, so log real balances are `−αμ`
  (`real_balances`).
* `bubble`, `bubble_converse`: `p_t + c λ^{−t}` is an equilibrium for
  every `c`, and every equilibrium differs from a given one by such a
  term; `bubble_not_bounded`: for `c ≠ 0` the bubble path is unbounded
  (in logs, `c < 0`, a price level collapsing to 0, is not excluded by
  nonnegativity).
* `announcement`: higher money at some future date (and no lower money
  from today on) raises the price level **today**, before the money is
  issued.
* `seign_le`, `seign_lt`, `seign_peak`, `seign_strictMonoOn`,
  `seign_strictAntiOn`: steady-state seigniorage `μ e^{−αμ}` (money growth
  times real balances, in Cagan's continuous-time approximation) rises
  up to `μ = 1/α`, falls after, and peaks at `1/(αe)`: the seigniorage
  Laffer curve.

**Deviations.** Perfect foresight; the seigniorage curve is the
continuous-time approximation (the exact discrete-time steady state
`(1 − e^{−μ})e^{−αμ}` peaks at `log(1 + 1/α)`, not formalized); the
two-equilibria property of the Laffer curve is not formalized.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace Cagan

open Finset Filter Topology Real

/-- Perfect-foresight equilibrium of the Cagan model. -/
def IsEq (α : ℝ) (m p : ℕ → ℝ) : Prop := ∀ t, m t - p t = -α * (p (t + 1) - p t)

/-- The discount factor `α/(1 + α)`. -/
def lam (α : ℝ) : ℝ := α / (1 + α)

variable {α : ℝ}

theorem lam_pos (hα : 0 < α) : 0 < lam α := div_pos hα (by linarith)

theorem lam_lt_one (hα : 0 < α) : lam α < 1 := by
  rw [lam, div_lt_one (by linarith)]; linarith

theorem one_sub_lam (hα : 0 < α) : 1 - lam α = 1 / (1 + α) := by
  have : (1 + α) ≠ 0 := by linarith
  rw [lam]; field_simp; ring

theorem step (hα : 0 < α) {m p : ℕ → ℝ} (h : IsEq α m p) (t : ℕ) :
    p t = (1 - lam α) * m t + lam α * p (t + 1) := by
  have h1 : (1 + α) ≠ 0 := by linarith
  rw [one_sub_lam hα, lam]
  field_simp
  linear_combination -(h t)

/-- **Iterating forward.** -/
theorem iterate (hα : 0 < α) {m p : ℕ → ℝ} (h : IsEq α m p) (t n : ℕ) :
    p t = (1 - lam α) * ∑ k ∈ range n, lam α ^ k * m (t + k) + lam α ^ n * p (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, step hα h (t + n), show t + n + 1 = t + (n + 1) by ring, pow_succ]
    ring

/-- **The no-bubble forward solution.** -/
theorem hasSum_forward (hα : 0 < α) {m p : ℕ → ℝ} (h : IsEq α m p) (t : ℕ)
    (hsum : Summable fun k => lam α ^ k * m (t + k))
    (htv : Tendsto (fun n => lam α ^ n * p (t + n)) atTop (𝓝 0)) :
    HasSum (fun k => (1 - lam α) * (lam α ^ k * m (t + k))) (p t) := by
  have hs' := hsum.mul_left (1 - lam α)
  rw [hs'.hasSum_iff_tendsto_nat]
  have := (tendsto_const_nhds (x := p t)).sub htv
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [iterate hα h t n, ← mul_sum]
  ring

/-- **Uniqueness under the no-bubble condition.** -/
theorem unique_tv (hα : 0 < α) {m p p' : ℕ → ℝ} (h : IsEq α m p) (h' : IsEq α m p') (t : ℕ)
    (hsum : Summable fun k => lam α ^ k * m (t + k))
    (htv : Tendsto (fun n => lam α ^ n * p (t + n)) atTop (𝓝 0))
    (htv' : Tendsto (fun n => lam α ^ n * p' (t + n)) atTop (𝓝 0)) : p t = p' t :=
  (hasSum_forward hα h t hsum htv).unique (hasSum_forward hα h' t hsum htv')

theorem summable_of_bounded (hα : 0 < α) {m : ℕ → ℝ} {B : ℝ} (hm : ∀ t, |m t| ≤ B) (t : ℕ) :
    Summable fun k => lam α ^ k * m (t + k) := by
  have h0 := lam_pos hα
  have h1 := lam_lt_one hα
  refine Summable.of_norm_bounded (g := fun k => B * lam α ^ k)
    ((summable_geometric_of_lt_one h0.le h1).mul_left B) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 k), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hm _) (pow_pos h0 k).le

theorem tv_of_bounded (hα : 0 < α) {p : ℕ → ℝ} {B : ℝ} (hp : ∀ t, |p t| ≤ B) (t : ℕ) :
    Tendsto (fun n => lam α ^ n * p (t + n)) atTop (𝓝 0) := by
  have h0 := lam_pos hα
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le (lam_lt_one hα)).mul_const B
  rw [zero_mul] at hg
  refine squeeze_zero_norm (fun n => ?_) hg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 n)]
  exact mul_le_mul_of_nonneg_left (hp _) (pow_pos h0 n).le

theorem hasSum_forward_bounded (hα : 0 < α) {m p : ℕ → ℝ} (h : IsEq α m p) {B : ℝ}
    (hm : ∀ t, |m t| ≤ B) (hp : ∀ t, |p t| ≤ B) (t : ℕ) :
    HasSum (fun k => (1 - lam α) * (lam α ^ k * m (t + k))) (p t) :=
  hasSum_forward hα h t (summable_of_bounded hα hm t) (tv_of_bounded hα hp t)

/-- **Bubbles**: adding `c λ^{−t}` preserves equilibrium. -/
theorem bubble (hα : 0 < α) {m p : ℕ → ℝ} (h : IsEq α m p) (c : ℝ) :
    IsEq α m (fun t => p t + c * (lam α)⁻¹ ^ t) := by
  intro t
  have h0 := (lam_pos hα).ne'
  have h1 : (1 + α) ≠ 0 := by linarith
  have e := h t
  simp only [pow_succ]
  have : -α * ((lam α)⁻¹ - 1) = -1 := by rw [lam]; field_simp; ring
  linear_combination e - c * (lam α)⁻¹ ^ t * this

/-- **Bubbles explode.** -/
theorem bubble_unbounded (hα : 0 < α) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℕ => |c * (lam α)⁻¹ ^ t|) atTop atTop := by
  have h1 : 1 < (lam α)⁻¹ := one_lt_inv_iff₀.2 ⟨lam_pos hα, lam_lt_one hα⟩
  simp_rw [abs_mul, abs_pow, abs_of_pos (inv_pos.2 (lam_pos hα))]
  exact (tendsto_pow_atTop_atTop_of_one_lt h1).const_mul_atTop (abs_pos.2 hc)

/-- **Constant money growth.** -/
theorem constant_growth (m0 μ : ℝ) :
    IsEq α (fun t => m0 + μ * t) (fun t => m0 + μ * t + α * μ) := by
  intro t; push_cast; ring

/-- **The constant-growth path is the fundamental solution.** -/
theorem constant_growth_fundamental (hα : 0 < α) (m0 μ : ℝ) (t : ℕ) :
    HasSum (fun k => (1 - lam α) * (lam α ^ k * (m0 + μ * ((t + k : ℕ) : ℝ))))
      (m0 + μ * t + α * μ) := by
  have h0 := lam_pos hα
  have h1 := lam_lt_one hα
  have hn : ‖lam α‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1
  refine hasSum_forward hα (constant_growth m0 μ) t ?_ ?_
  · have hs1 := (summable_geometric_of_lt_one h0.le h1).mul_left (m0 + μ * t)
    have hs2 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left μ
    refine (hs1.add hs2).congr fun k => ?_
    push_cast; ring
  · have e1 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const (m0 + μ * t + α * μ)
    have e2 := (tendsto_self_mul_const_pow_of_lt_one h0.le h1).mul_const μ
    rw [zero_mul] at e1 e2
    have := e1.add e2
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast; ring

/-- Log real balances along constant money growth. -/
theorem real_balances (m0 μ : ℝ) (t : ℕ) :
    (m0 + μ * t) - (m0 + μ * t + α * μ) = -α * μ := by ring

/-- **Every equilibrium is a given one plus a bubble.** -/
theorem bubble_converse (hα : 0 < α) {m p q : ℕ → ℝ} (h : IsEq α m p) (hq : IsEq α m q) (t : ℕ) :
    q t = p t + (q 0 - p 0) * (lam α)⁻¹ ^ t := by
  have h0 := (lam_pos hα).ne'
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 := step hα h t
    have e2 := step hα hq t
    have : q (t + 1) - p (t + 1) = (q t - p t) * (lam α)⁻¹ := by
      field_simp; linear_combination e1 - e2
    rw [pow_succ]
    linear_combination this + ih * (lam α)⁻¹ - 0 * ih

/-- **Bubbles violate boundedness.** -/
theorem bubble_not_bounded (hα : 0 < α) {p : ℕ → ℝ} {B : ℝ} (hp : ∀ t, |p t| ≤ B) {c : ℝ}
    (hc : c ≠ 0) : ¬ ∃ B', ∀ t, |p t + c * (lam α)⁻¹ ^ t| ≤ B' := by
  rintro ⟨B', hB'⟩
  obtain ⟨t, ht⟩ := ((bubble_unbounded hα hc).eventually_gt_atTop (B + B')).exists
  have h1 := hB' t
  have h2 := hp t
  have : |c * (lam α)⁻¹ ^ t| ≤ |p t + c * (lam α)⁻¹ ^ t| + |p t| := by
    calc |c * (lam α)⁻¹ ^ t| = |(p t + c * (lam α)⁻¹ ^ t) - p t| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

/-- **Announcement effects**: higher money at some future date (and no lower
money from today on) raises the price level today. -/
theorem announcement (hα : 0 < α) {m m' p p' : ℕ → ℝ} (h : IsEq α m p) (h' : IsEq α m' p')
    {B : ℝ} (hm : ∀ t, |m t| ≤ B) (hm' : ∀ t, |m' t| ≤ B) (hp : ∀ t, |p t| ≤ B)
    (hp' : ∀ t, |p' t| ≤ B) (t : ℕ) (hle : ∀ k, m (t + k) ≤ m' (t + k))
    (hlt : ∃ k, 0 < k ∧ m (t + k) < m' (t + k)) : p t < p' t := by
  have h0 := lam_pos hα
  have h1 : 0 < 1 - lam α := by linarith [lam_lt_one hα]
  obtain ⟨k, -, hk⟩ := hlt
  exact hasSum_lt (f := fun k => (1 - lam α) * (lam α ^ k * m (t + k)))
    (g := fun k => (1 - lam α) * (lam α ^ k * m' (t + k)))
    (fun k => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle _) (pow_pos h0 k).le) h1.le)
    (i := k) (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hk (pow_pos h0 _)) h1)
    (hasSum_forward_bounded hα h hm hp t) (hasSum_forward_bounded hα h' hm' hp' t)

/-- Steady-state seigniorage at money growth `μ`. -/
def seign (α μ : ℝ) : ℝ := μ * exp (-α * μ)

/-- **The seigniorage Laffer curve peaks at `1/α`.** -/
theorem seign_le (hα : 0 < α) (μ : ℝ) : seign α μ ≤ seign α (1 / α) := by
  have key := add_one_le_exp (α * μ - 1)
  unfold seign
  have e1 : -α * (1 / α) = -1 := by field_simp
  rw [e1]
  have hE : exp (-α * μ) * exp (α * μ - 1) = exp (-1) := by rw [← exp_add]; ring_nf
  have hpos := exp_pos (-α * μ)
  -- `α μ e^{−αμ} ≤ e^{−αμ} e^{αμ − 1} = e^{−1}`
  have : α * μ * exp (-α * μ) ≤ exp (-1) := by
    rw [← hE]; nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hα]
  linarith

theorem seign_lt (hα : 0 < α) {μ : ℝ} (hμ : μ ≠ 1 / α) : seign α μ < seign α (1 / α) := by
  have hx : α * μ - 1 ≠ 0 := by
    intro h; apply hμ; field_simp; linarith
  have key := add_one_lt_exp hx
  unfold seign
  have e1 : -α * (1 / α) = -1 := by field_simp
  rw [e1]
  have hE : exp (-α * μ) * exp (α * μ - 1) = exp (-1) := by rw [← exp_add]; ring_nf
  have hpos := exp_pos (-α * μ)
  have : α * μ * exp (-α * μ) < exp (-1) := by
    rw [← hE]; nlinarith
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hα]
  linarith

theorem seign_peak (hα : 0 < α) : seign α (1 / α) = 1 / (α * exp 1) := by
  unfold seign
  rw [show -α * (1 / α) = -1 by field_simp, exp_neg]
  field_simp

theorem hasDerivAt_seign (α μ : ℝ) :
    HasDerivAt (seign α) (exp (-α * μ) * (1 - α * μ)) μ := by
  have h1 : HasDerivAt (fun x => exp (-α * x)) (exp (-α * μ) * (-α)) μ := by
    have := ((hasDerivAt_id μ).const_mul (-α)).exp
    simpa using this
  have := (hasDerivAt_id μ).mul h1
  convert this using 1
  · funext x; simp only [seign, Pi.mul_apply, id]
  · simp; ring

theorem continuous_seign (α : ℝ) : Continuous (seign α) := by
  unfold seign; fun_prop

/-- **The Laffer curve rises up to `1/α`.** -/
theorem seign_strictMonoOn (hα : 0 < α) : StrictMonoOn (seign α) (Set.Iic (1 / α)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_seign α).continuousOn
    (fun x hx => ?_)
  rw [interior_Iic] at hx
  rw [(hasDerivAt_seign α x).deriv]
  have : α * x < 1 := by
    have := (lt_div_iff₀ hα).1 (by simpa using hx : x < 1 / α); linarith
  exact mul_pos (exp_pos _) (by linarith)

/-- **The Laffer curve falls beyond `1/α`.** -/
theorem seign_strictAntiOn (hα : 0 < α) : StrictAntiOn (seign α) (Set.Ici (1 / α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_seign α).continuousOn
    (fun x hx => ?_)
  rw [interior_Ici] at hx
  rw [(hasDerivAt_seign α x).deriv]
  have : 1 < α * x := by
    have := (div_lt_iff₀ hα).1 (by simpa using hx : 1 / α < x); linarith
  exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith)

end Cagan
end Econ

end
