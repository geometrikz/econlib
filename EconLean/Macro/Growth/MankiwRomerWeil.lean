/-
# Mankiw–Romer–Weil: the Solow model augmented with human capital

Mankiw, Romer and Weil (1992), "A Contribution to the Empirics of Economic
Growth", QJE 107(2); Romer, *Advanced Macroeconomics*, §1.8; Acemoglu,
*Introduction to Modern Economic Growth*, §3.3.

**Setting.** Per effective worker, output is `y = k^α h^β` with `α, β > 0`
and `α + β < 1`. Fractions `s_k, s_h ∈ (0, 1)` of output are invested in
physical and human capital, with `s_k + s_h < 1` so consumption is
positive, and both depreciate at the common effective rate
`m = n + g + δ > 0` (taken as a primitive):
`k̇ = s_k y − m k`, `ḣ = s_h y − m h`.

**Results.**
* `isSS_iff`, `existsUnique_ss`: the interior steady state is unique, with
  `(1 − α − β) log k* = (1 − β) log s_k + β log s_h − log m` and
  `(1 − α − β) log h* = α log s_k + (1 − α) log s_h − log m`.
* `log_y_ss`: steady-state income per effective worker
  `log y* = [α log s_k + β log s_h − (α + β) log m] / (1 − α − β)`;
  `log_income_per_worker`: income per worker on the balanced path is
  `log A₀ + g t + log y*`, the deterministic part of MRW's estimating
  equation (their identifying assumption that `log A₀` is orthogonal to
  saving and population growth is outside the formalization).
* `saving_effect`: across steady states differing only in `s_k`, log income
  differs by `α/(1 − α − β)` times the log difference in `s_k`. Both MRW
  coefficients, `α/(1 − α − β)` on `log s_k` and `(α + β)/(1 − α − β)` on
  `log m`, exceed the textbook Solow value `α/(1 − α)` when `β > 0`
  (`elasticity_gt_solow`).
* `mrw_calibration`: with `α = β = 1/3`, the steady-state log income is
  `log s_k + log s_h − 2 log m`.
* `gap_decay`: along any path on `[0, ∞)`, the level gap
  `s_k h − s_h k` decays like `e^{−m t}` (this uses only the common
  depreciation rate, not Cobb–Douglas); `ratio_tendsto`: if physical
  capital stays bounded away from zero, `h/k → s_h/s_k`, the ray on which
  the steady state lies.

**Deviations.** Exogenous constant saving rates; continuous time; `m`
is a primitive rather than `n + g + δ`; global convergence of `(k, h)` to
the steady state and the local convergence speed `(1 − α − β) m` are not
formalized.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace Econ
namespace MankiwRomerWeil

open Real Set

structure Params where
  α : ℝ
  β : ℝ
  sk : ℝ
  sh : ℝ
  m : ℝ
  hα : 0 < α
  hβ : 0 < β
  hαβ : α + β < 1
  hsk : 0 < sk
  hsh : 0 < sh
  hs : sk + sh < 1
  hm : 0 < m

namespace Params
variable (P : Params)

/-- Output per effective worker. -/
def y (k h : ℝ) : ℝ := k ^ P.α * h ^ P.β

/-- An interior steady state. -/
def IsSS (k h : ℝ) : Prop :=
  0 < k ∧ 0 < h ∧ P.sk * P.y k h = P.m * k ∧ P.sh * P.y k h = P.m * h

/-- Steady-state log physical capital. -/
def K : ℝ := ((1 - P.β) * log P.sk + P.β * log P.sh - log P.m) / (1 - P.α - P.β)

/-- Steady-state log human capital. -/
def H : ℝ := (P.α * log P.sk + (1 - P.α) * log P.sh - log P.m) / (1 - P.α - P.β)

theorem den_pos : 0 < 1 - P.α - P.β := by linarith [P.hαβ]

theorem log_y {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    log (P.y k h) = P.α * log k + P.β * log h := by
  unfold y
  rw [log_mul (rpow_pos_of_pos hk _).ne' (rpow_pos_of_pos hh _).ne', log_rpow hk, log_rpow hh]

theorem y_pos {k h : ℝ} (hk : 0 < k) (hh : 0 < h) : 0 < P.y k h :=
  mul_pos (rpow_pos_of_pos hk _) (rpow_pos_of_pos hh _)

/-- **Steady state characterization.** -/
theorem isSS_iff {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    P.IsSS k h ↔ log k = P.K ∧ log h = P.H := by
  have hd := P.den_pos
  have hy := P.y_pos hk hh
  have hl := P.log_y hk hh
  have e1 : ∀ c x : ℝ, 0 < c → 0 < x →
      (c * P.y k h = P.m * x ↔ log c + P.α * log k + P.β * log h = log P.m + log x) := by
    intro c x hc hx
    constructor
    · intro e
      have := congrArg log e
      rw [log_mul hc.ne' hy.ne', log_mul P.hm.ne' hx.ne'] at this
      linarith
    · intro e
      apply log_injOn_pos (mul_pos hc hy) (mul_pos P.hm hx)
      rw [log_mul hc.ne' hy.ne', log_mul P.hm.ne' hx.ne']
      linarith
  unfold IsSS
  rw [e1 _ _ P.hsk hk, e1 _ _ P.hsh hh]
  unfold K H
  constructor
  · rintro ⟨-, -, a, b⟩
    constructor
    · rw [eq_div_iff hd.ne']; linear_combination -(1 - P.β) * a - P.β * b
    · rw [eq_div_iff hd.ne']; linear_combination -P.α * a - (1 - P.α) * b
  · rintro ⟨a, b⟩
    refine ⟨hk, hh, ?_, ?_⟩
    · rw [a, b]; field_simp; ring
    · rw [a, b]; field_simp; ring

/-- The unique interior steady state. -/
theorem existsUnique_ss : ∃! kh : ℝ × ℝ, P.IsSS kh.1 kh.2 := by
  refine ⟨(exp P.K, exp P.H), ?_, ?_⟩
  · exact (P.isSS_iff (exp_pos _) (exp_pos _)).mpr ⟨log_exp _, log_exp _⟩
  · rintro ⟨k, h⟩ hs
    obtain ⟨a, b⟩ := (P.isSS_iff hs.1 hs.2.1).mp hs
    simp only [Prod.mk.injEq]
    exact ⟨by rw [← a, exp_log hs.1], by rw [← b, exp_log hs.2.1]⟩

/-- **Steady-state income per effective worker** (the deterministic core of
MRW's estimating equation; see `log_income_per_worker`). -/
theorem log_y_ss {k h : ℝ} (hs : P.IsSS k h) :
    log (P.y k h) =
      (P.α * log P.sk + P.β * log P.sh - (P.α + P.β) * log P.m) / (1 - P.α - P.β) := by
  obtain ⟨a, b⟩ := (P.isSS_iff hs.1 hs.2.1).mp hs
  rw [P.log_y hs.1 hs.2.1, a, b]
  unfold K H
  have := P.den_pos.ne'
  field_simp
  ring

/-- **Income per worker** on the balanced growth path with technology
`A₀ e^{g t}`. -/
theorem log_income_per_worker {k h : ℝ} (hs : P.IsSS k h) {A0 : ℝ} (hA : 0 < A0) (g t : ℝ) :
    log (A0 * exp (g * t) * P.y k h) = log A0 + g * t +
      (P.α * log P.sk + P.β * log P.sh - (P.α + P.β) * log P.m) / (1 - P.α - P.β) := by
  rw [log_mul (mul_pos hA (exp_pos _)).ne' (P.y_pos hs.1 hs.2.1).ne',
    log_mul hA.ne' (exp_pos _).ne', log_exp, P.log_y_ss hs]

/-- **Saving effect**: two economies differing only in `s_k`; their
steady-state log incomes differ by `α/(1 − α − β)` times the log
difference in physical-capital saving rates. -/
theorem saving_effect (Q : Params) (hα : P.α = Q.α) (hβ : P.β = Q.β) (hsh : P.sh = Q.sh)
    (hm : P.m = Q.m) {k h k' h' : ℝ} (hs : P.IsSS k h) (hs' : Q.IsSS k' h') :
    log (Q.y k' h') - log (P.y k h) =
      P.α / (1 - P.α - P.β) * (log Q.sk - log P.sk) := by
  rw [P.log_y_ss hs, Q.log_y_ss hs', ← hα, ← hβ, ← hsh, ← hm]
  have := P.den_pos.ne'
  field_simp
  ring

/-- Human capital raises both MRW coefficients (on `log s_k` and, in
absolute value, on `log m`) above the Solow value `α/(1 − α)`. -/
theorem elasticity_gt_solow : P.α / (1 - P.α) < P.α / (1 - P.α - P.β) ∧
    P.α / (1 - P.α) < (P.α + P.β) / (1 - P.α - P.β) := by
  have h1 : P.α / (1 - P.α) < P.α / (1 - P.α - P.β) :=
    div_lt_div_of_pos_left P.hα P.den_pos (by linarith [P.hβ])
  refine ⟨h1, h1.trans ?_⟩
  exact div_lt_div_of_pos_right (by linarith [P.hβ]) P.den_pos

/-- **MRW calibration** `α = β = 1/3`: steady-state log income is
`log s_k + log s_h − 2 log m`. -/
theorem mrw_calibration (hα : P.α = 1 / 3) (hβ : P.β = 1 / 3) {k h : ℝ} (hs : P.IsSS k h) :
    log (P.y k h) = log P.sk + log P.sh - 2 * log P.m := by
  rw [P.log_y_ss hs, hα, hβ]
  ring

/-- A path of the augmented Solow model on `[0, ∞)` (one-sided derivative
at `0`). -/
def IsPath (k h : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → 0 < k t ∧ 0 < h t ∧
    HasDerivWithinAt k (P.sk * P.y (k t) (h t) - P.m * k t) (Ici 0) t ∧
    HasDerivWithinAt h (P.sh * P.y (k t) (h t) - P.m * h t) (Ici 0) t

/-- The steady state is a path, so `IsPath` is not vacuous. -/
theorem ss_isPath {k h : ℝ} (hs : P.IsSS k h) : P.IsPath (fun _ => k) (fun _ => h) := by
  obtain ⟨hk, hh, a, b⟩ := hs
  intro t _
  refine ⟨hk, hh, ?_, ?_⟩
  · rw [a, sub_self]; exact hasDerivWithinAt_const t _ k
  · rw [b, sub_self]; exact hasDerivWithinAt_const t _ h

/-- **Composition gap decays**: along any path,
`s_k h(t) − s_h k(t) = e^{−m t} (s_k h(0) − s_h k(0))`. -/
theorem gap_decay {k h : ℝ → ℝ} (hp : P.IsPath k h) {t : ℝ} (ht : 0 ≤ t) :
    P.sk * h t - P.sh * k t = exp (-(P.m * t)) * (P.sk * h 0 - P.sh * k 0) := by
  set v : ℝ → ℝ := fun s => exp (P.m * s) * (P.sk * h s - P.sh * k s) with hv
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt v 0 (Ici 0) s := by
    intro s hs
    obtain ⟨-, -, dk, dh⟩ := hp s hs
    have he : HasDerivAt (fun s => exp (P.m * s)) (exp (P.m * s) * P.m) s := by
      simpa using ((hasDerivAt_id s).const_mul P.m).exp
    have hg : HasDerivWithinAt (fun s => P.sk * h s - P.sh * k s)
        (P.sk * (P.sh * P.y (k s) (h s) - P.m * h s) - P.sh * (P.sk * P.y (k s) (h s) - P.m * k s))
        (Ici 0) s := (dh.const_mul P.sk).sub (dk.const_mul P.sh)
    refine (he.hasDerivWithinAt.mul hg).congr_deriv ?_
    ring
  have hcont : ContinuousOn v (Icc 0 t) := fun s hs =>
    ((hderiv s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp only [hv, mul_zero, exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- **Convergence of the capital ratio**: if physical capital stays bounded
away from zero, `h/k → s_h/s_k`. The lower bound is an assumption on the
path (it would follow from global convergence, which is not formalized). -/
theorem ratio_tendsto {k h : ℝ → ℝ} (hp : P.IsPath k h) {c : ℝ} (hc : 0 < c)
    (hk : ∀ t, 0 ≤ t → c ≤ k t) :
    Filter.Tendsto (fun t => h t / k t) Filter.atTop (nhds (P.sh / P.sk)) := by
  set u0 := P.sk * h 0 - P.sh * k 0
  have hdecay : Filter.Tendsto (fun t => exp (-(P.m * t)) * |u0| / (P.sk * c))
      Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun t => -(P.m * t)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop P.hm)
    have := ((Real.tendsto_exp_atBot.comp this).mul_const |u0|).div_const (P.sk * c)
    simpa using this
  have hrem : Filter.Tendsto (fun t => h t / k t - P.sh / P.sk) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    have hkt : 0 < k t := (hp t ht).1
    have e : h t / k t - P.sh / P.sk = (P.sk * h t - P.sh * k t) / (P.sk * k t) := by
      have := P.hsk.ne'; field_simp
    rw [e, P.gap_decay hp ht, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (mul_pos P.hsk hkt), mul_div_assoc]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos P.hsk hc)
        (mul_le_mul_of_nonneg_left (hk t ht) P.hsk.le)) (exp_pos _).le
  have := hrem.add_const (P.sh / P.sk)
  simpa using this

end Params
end MankiwRomerWeil
end Econ

end
