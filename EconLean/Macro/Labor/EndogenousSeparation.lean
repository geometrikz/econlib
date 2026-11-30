/-
# Endogenous job destruction (Mortensen–Pissarides)

Mortensen and Pissarides (1994), "Job Creation and Job Destruction in the
Theory of Unemployment", REStud; Pissarides, *Equilibrium Unemployment
Theory* (2000), ch. 2; Ljungqvist and Sargent, ch. 28.

**Setting.** Continuous time, interest rate `r ≥ 0`. Matches produce `x`
with idiosyncratic productivity `x ∈ [0, 1]`; new matches start at `x = 1`
and at Poisson rate `λ > 0` draw a new `x` from the uniform distribution
on `[0, 1]`. Workers have Nash bargaining power `β ∈ (0, 1)`, the value of
non-work is `b`, vacancies cost `c > 0`, and matching is Cobb–Douglas with
vacancy-filling rate `q(θ) = Aθ^{−η}`, `η ∈ (0, 1)`. Jobs are destroyed
when `x` falls below the reservation productivity `R`. The two equilibrium
conditions (Pissarides (2.13)–(2.14) with uniform `G`, using
`∫_R^1 (s − R) ds = (1 − R)²/2`) are

* job creation (`JC`): `(1 − β)(1 − R)/(r + λ) = c/q(θ)`;
* job destruction (`JD`): `R − b + λ(1 − R)²/(2(r + λ)) = β c θ/(1 − β)`.

**Results.**
* `jc_iff`: job creation holds iff `θ = θ_JC(R) = (K(1 − R))^{1/η}` with
  `K = A(1 − β)/(c(r + λ))`; `thetaJC_strictAntiOn`: the JC curve slopes
  down in `(R, θ)`.
* `gap_strictMonoOn`: substituting JC into JD gives a strictly increasing
  function of `R` on `[0, 1]`.
* `existsUnique_gap`, `existsUnique_eq`: if `b < 1` and the gap is
  negative at `R = 0` (`gap_zero_neg_of`: e.g. when `b ≥ λ/(2(r + λ))`,
  compatible with `b < 1`), there is a **unique equilibrium** `(R, θ)` with
  `0 < R < 1`; `no_interior_of`: if the gap is non-negative at `R = 0` there
  is no interior equilibrium (no job destruction).
* `benefits_raise_destruction`: higher `b` raises the reservation
  productivity and lowers tightness; `benefits_flows`: the separation rate
  `λR` rises and the job-finding rate `f(θ)` falls; and
  (`benefits_raise_unemployment`) steady-state unemployment
  `u = λR/(λR + f(θ))` rises.
* `productivity_lowers_destruction`: with aggregate productivity `p` and
  Pissarides's convention that vacancy costs scale with `p` (cost `pc`),
  dividing JC and JD by `p` leaves the conditions above with `b/p` in place
  of `b`; so higher productivity lowers `R` and raises `θ`: job destruction
  is countercyclical.

**Deviations.** The job-creation and job-destruction conditions
(Pissarides (2.13)–(2.14), derived there from the Bellman equations and
Nash sharing, with outside option `rU = b + βcθ/(1 − β)`) are taken as
primitives, not derived; uniform shock distribution; aggregate
productivity enters only through `b/p`; steady state only; `λ` here is the
shock arrival rate.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace MPSeparation

open Real Set

/-- Parameters. -/
structure Params where
  A : ℝ
  η : ℝ
  c : ℝ
  β : ℝ
  r : ℝ
  lam : ℝ
  hA : 0 < A
  hη0 : 0 < η
  hη1 : η < 1
  hc : 0 < c
  hβ0 : 0 < β
  hβ1 : β < 1
  hr : 0 ≤ r
  hlam : 0 < lam

namespace Params

variable (P : Params)

/-- Vacancy-filling and job-finding rates. -/
def fillRate (θ : ℝ) : ℝ := P.A * θ ^ (-P.η)
def findRate (θ : ℝ) : ℝ := P.A * θ ^ (1 - P.η)

/-- Job creation. -/
def JC (R θ : ℝ) : Prop := (1 - P.β) * (1 - R) / (P.r + P.lam) = P.c / P.fillRate θ

/-- Job destruction. -/
def JD (b R θ : ℝ) : Prop :=
  R - b + P.lam * (1 - R) ^ 2 / (2 * (P.r + P.lam)) = P.β * P.c * θ / (1 - P.β)

/-- Equilibrium. -/
def IsEq (b R θ : ℝ) : Prop := 0 < R ∧ R < 1 ∧ 0 < θ ∧ P.JC R θ ∧ P.JD b R θ

def K : ℝ := P.A * (1 - P.β) / (P.c * (P.r + P.lam))

theorem K_pos : 0 < P.K := by
  have := P.hA; have := P.hc; have := P.hlam; have := P.hr
  have : 0 < 1 - P.β := by linarith [P.hβ1]
  unfold K; positivity

/-- The job-creation curve. -/
def thetaJC (R : ℝ) : ℝ := (P.K * (1 - R)) ^ (1 / P.η)

theorem thetaJC_pos {R : ℝ} (hR : R < 1) : 0 < P.thetaJC R :=
  rpow_pos_of_pos (mul_pos P.K_pos (by linarith)) _

theorem jc_iff {R θ : ℝ} (hR : R < 1) (hθ : 0 < θ) : P.JC R θ ↔ θ = P.thetaJC R := by
  have hrl : 0 < P.r + P.lam := by linarith [P.hr, P.hlam]
  have hb : 0 < 1 - P.β := by linarith [P.hβ1]
  have hK := P.K_pos
  have hpos : 0 < P.K * (1 - R) := mul_pos hK (by linarith)
  have hθη : 0 < θ ^ P.η := rpow_pos_of_pos hθ _
  have hη := P.hη0.ne'
  have hfill : P.c / P.fillRate θ = P.c * θ ^ P.η / P.A := by
    rw [fillRate, rpow_neg hθ.le]; field_simp
  have key : P.JC R θ ↔ θ ^ P.η = P.K * (1 - R) := by
    rw [JC, hfill, K]
    have := P.hA.ne'; have := P.hc.ne'
    constructor <;> intro e
    · field_simp at e ⊢; linear_combination -e
    · field_simp at e ⊢; linear_combination -e
  rw [key, thetaJC]
  constructor
  · intro e; rw [← e, ← rpow_mul hθ.le, mul_one_div_cancel hη, rpow_one]
  · intro e; rw [e, ← rpow_mul hpos.le, one_div_mul_cancel hη, rpow_one]

theorem thetaJC_strictAntiOn : StrictAntiOn P.thetaJC (Iic 1) := by
  intro a ha b hb hab
  have hK := P.K_pos
  exact rpow_lt_rpow (mul_nonneg hK.le (by simp at hb; linarith))
    (mul_lt_mul_of_pos_left (by linarith) hK) (one_div_pos.2 P.hη0)

theorem thetaJC_antitoneOn : AntitoneOn P.thetaJC (Iic 1) := P.thetaJC_strictAntiOn.antitoneOn

theorem thetaJC_one : P.thetaJC 1 = 0 := by
  simp only [thetaJC, sub_self, mul_zero]
  exact zero_rpow (one_div_pos.2 P.hη0).ne'

/-- JD minus JC-substituted vacancy costs. -/
def gap (b R : ℝ) : ℝ :=
  R - b + P.lam * (1 - R) ^ 2 / (2 * (P.r + P.lam)) - P.β * P.c * P.thetaJC R / (1 - P.β)

theorem gap_strictMonoOn (b : ℝ) : StrictMonoOn (P.gap b) (Icc 0 1) := by
  intro x hx y hy hxy
  have hrl : 0 < P.r + P.lam := by linarith [P.hr, P.hlam]
  have hb : 0 < 1 - P.β := by linarith [P.hβ1]
  have ht : P.thetaJC y ≤ P.thetaJC x := P.thetaJC_antitoneOn (by simp; exact hx.2)
    (by simp; exact hy.2) hxy.le
  have hcoef : 0 ≤ P.β * P.c / (1 - P.β) := by have := P.hβ0; have := P.hc; positivity
  have h1 : P.β * P.c * P.thetaJC y / (1 - P.β) ≤ P.β * P.c * P.thetaJC x / (1 - P.β) := by
    rw [mul_div_right_comm, mul_div_right_comm (P.β * P.c)]
    exact mul_le_mul_of_nonneg_left ht hcoef
  -- the quadratic part
  have h2 : x + P.lam * (1 - x) ^ 2 / (2 * (P.r + P.lam)) <
      y + P.lam * (1 - y) ^ 2 / (2 * (P.r + P.lam)) := by
    have hd : P.lam * (1 - x) ^ 2 / (2 * (P.r + P.lam)) - P.lam * (1 - y) ^ 2 / (2 * (P.r + P.lam))
        = (y - x) * (P.lam * (2 - x - y) / (2 * (P.r + P.lam))) := by
      field_simp; ring
    have hlt : P.lam * (2 - x - y) / (2 * (P.r + P.lam)) < 1 := by
      rw [div_lt_one (by positivity)]
      have := P.hlam; have := P.hr
      nlinarith [hx.1, hy.1]
    nlinarith
  unfold gap
  linarith

theorem continuousOn_gap (b : ℝ) : ContinuousOn (P.gap b) (Icc 0 1) := by
  have ht : Continuous P.thetaJC := by
    unfold thetaJC
    exact (continuous_const.mul (continuous_const.sub continuous_id)).rpow_const
      (fun _ => Or.inr (one_div_pos.2 P.hη0).le)
  unfold gap
  exact (by fun_prop : Continuous fun R => R - b + P.lam * (1 - R) ^ 2 / (2 * (P.r + P.lam)) -
    P.β * P.c * P.thetaJC R / (1 - P.β)).continuousOn

theorem gap_one (b : ℝ) : P.gap b 1 = 1 - b := by simp [gap, thetaJC_one]

/-- Equilibria are exactly the interior zeros of the gap. -/
theorem isEq_iff {b R θ : ℝ} :
    P.IsEq b R θ ↔ 0 < R ∧ R < 1 ∧ P.gap b R = 0 ∧ θ = P.thetaJC R := by
  constructor
  · rintro ⟨h0, h1, hθ, hjc, hjd⟩
    have e := (P.jc_iff h1 hθ).1 hjc
    refine ⟨h0, h1, ?_, e⟩
    unfold gap JD at *; rw [← e, hjd]; ring
  · rintro ⟨h0, h1, hg, e⟩
    have hθ : 0 < θ := e ▸ P.thetaJC_pos h1
    refine ⟨h0, h1, hθ, (P.jc_iff h1 hθ).2 e, ?_⟩
    unfold gap at hg; unfold JD; rw [e]; linarith

/-- **Existence and uniqueness of the reservation productivity.** -/
theorem existsUnique_gap {b : ℝ} (hb : b < 1) (hlow : P.gap b 0 < 0) :
    ∃! R, 0 < R ∧ R < 1 ∧ P.gap b R = 0 := by
  have hcont := P.continuousOn_gap b
  obtain ⟨R, hR, hz⟩ := intermediate_value_Icc (zero_le_one) hcont
    (show (0 : ℝ) ∈ Icc (P.gap b 0) (P.gap b 1) from ⟨hlow.le, by rw [gap_one]; linarith⟩)
  have hR0 : 0 < R := by
    rcases hR.1.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  have hR1 : R < 1 := by
    rcases hR.2.lt_or_eq with h | h
    · exact h
    · subst h; rw [gap_one] at hz; linarith
  refine ⟨R, ⟨hR0, hR1, hz⟩, fun R' ⟨h0, h1, hz'⟩ => ?_⟩
  exact (P.gap_strictMonoOn b).injOn ⟨h0.le, h1.le⟩ ⟨hR0.le, hR1.le⟩ (hz'.trans hz.symm)

/-- **Existence and uniqueness of equilibrium `(R, θ)`.** -/
theorem existsUnique_eq {b : ℝ} (hb : b < 1) (hlow : P.gap b 0 < 0) :
    ∃! q : ℝ × ℝ, P.IsEq b q.1 q.2 := by
  obtain ⟨R, hR, huniq⟩ := P.existsUnique_gap hb hlow
  refine ⟨(R, P.thetaJC R), P.isEq_iff.2 ⟨hR.1, hR.2.1, hR.2.2, rfl⟩, fun q hq => ?_⟩
  obtain ⟨h0, h1, hg, e⟩ := P.isEq_iff.1 hq
  have := huniq q.1 ⟨h0, h1, hg⟩
  ext
  · exact this
  · simp only; rw [e, this]

/-- **No interior equilibrium** when the gap is non-negative at `R = 0`. -/
theorem no_interior_of {b : ℝ} (hlow : 0 ≤ P.gap b 0) {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    P.gap b R ≠ 0 := by
  have := P.gap_strictMonoOn b ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1.le⟩ h0
  linarith [this]

/-- A sufficient condition for an interior reservation productivity. -/
theorem gap_zero_neg_of {b : ℝ} (hb : P.lam / (2 * (P.r + P.lam)) ≤ b) : P.gap b 0 < 0 := by
  have ht := P.thetaJC_pos (show (0:ℝ) < 1 by norm_num)
  have h1 : 0 < 1 - P.β := by linarith [P.hβ1]
  have : 0 < P.β * P.c * P.thetaJC 0 / (1 - P.β) := by
    have := P.hβ0; have := P.hc
    positivity
  simp only [gap]
  norm_num
  linarith

/-- **Higher benefits raise job destruction and lower tightness.** -/
theorem benefits_raise_destruction {b b' R R' : ℝ} (hbb : b < b')
    (hR : 0 < R ∧ R < 1 ∧ P.gap b R = 0) (hR' : 0 < R' ∧ R' < 1 ∧ P.gap b' R' = 0) :
    R < R' ∧ P.thetaJC R' < P.thetaJC R := by
  have hlt : P.gap b' R < P.gap b' R' := by
    have : P.gap b' R = P.gap b R - (b' - b) := by simp [gap]; ring
    rw [this, hR.2.2, hR'.2.2]; linarith
  have hRR : R < R' := by
    by_contra hc; push Not at hc
    have := (P.gap_strictMonoOn b').monotoneOn ⟨hR'.1.le, hR'.2.1.le⟩ ⟨hR.1.le, hR.2.1.le⟩ hc
    linarith
  exact ⟨hRR, P.thetaJC_strictAntiOn (by simp; exact hR.2.1.le) (by simp; exact hR'.2.1.le) hRR⟩

/-- **Benefits and flows**: separations rise, job finding falls. -/
theorem benefits_flows {b b' R R' : ℝ} (hbb : b < b')
    (hR : 0 < R ∧ R < 1 ∧ P.gap b R = 0) (hR' : 0 < R' ∧ R' < 1 ∧ P.gap b' R' = 0) :
    P.lam * R < P.lam * R' ∧ P.findRate (P.thetaJC R') < P.findRate (P.thetaJC R) := by
  obtain ⟨hRR, hθ⟩ := P.benefits_raise_destruction hbb hR hR'
  have hθ' := P.thetaJC_pos hR'.2.1
  refine ⟨mul_lt_mul_of_pos_left hRR P.hlam, ?_⟩
  unfold findRate
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow hθ'.le hθ (by linarith [P.hη1])) P.hA

/-- **Countercyclical job destruction**: with vacancy costs scaled by
productivity, higher productivity `p` (with `b > 0`) lowers the reservation
productivity and raises tightness. -/
theorem productivity_lowers_destruction {b p p' R R' : ℝ} (hb : 0 < b) (hp : 0 < p)
    (hpp : p < p') (hR : 0 < R ∧ R < 1 ∧ P.gap (b / p) R = 0)
    (hR' : 0 < R' ∧ R' < 1 ∧ P.gap (b / p') R' = 0) :
    R' < R ∧ P.thetaJC R < P.thetaJC R' :=
  P.benefits_raise_destruction (div_lt_div_of_pos_left hb hp hpp) hR' hR

/-- Steady-state unemployment `u = λR/(λR + f(θ))`. -/
def unemp (R θ : ℝ) : ℝ := P.lam * R / (P.lam * R + P.findRate θ)

/-- **Higher benefits raise unemployment.** -/
theorem benefits_raise_unemployment {b b' R R' : ℝ} (hbb : b < b')
    (hR : 0 < R ∧ R < 1 ∧ P.gap b R = 0) (hR' : 0 < R' ∧ R' < 1 ∧ P.gap b' R' = 0) :
    P.unemp R (P.thetaJC R) < P.unemp R' (P.thetaJC R') := by
  obtain ⟨hRR, hθ⟩ := P.benefits_raise_destruction hbb hR hR'
  have hθ' := P.thetaJC_pos hR'.2.1
  have hf : P.findRate (P.thetaJC R') < P.findRate (P.thetaJC R) := by
    unfold findRate
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow hθ'.le hθ (by linarith [P.hη1])) P.hA
  have hf0 : 0 < P.findRate (P.thetaJC R') := mul_pos P.hA (rpow_pos_of_pos hθ' _)
  have hl := P.hlam
  unfold unemp
  have hf1 : 0 < P.findRate (P.thetaJC R) := hf0.trans hf
  rw [div_lt_div_iff₀ (by nlinarith [hR.1]) (by nlinarith [hR'.1])]
  have e1 : R * P.findRate (P.thetaJC R') < R * P.findRate (P.thetaJC R) :=
    mul_lt_mul_of_pos_left hf hR.1
  have e2 : R * P.findRate (P.thetaJC R) < R' * P.findRate (P.thetaJC R) :=
    mul_lt_mul_of_pos_right hRR hf1
  nlinarith [mul_lt_mul_of_pos_left (e1.trans e2) hl]

end Params
end MPSeparation
end Econ

end
