/-
# Kremer: population growth and technological change, one million B.C. to 1990

Kremer (1993), QJE 108(3); Jones, "Was an Industrial Revolution
Inevitable?" (2001); Galor, *Unified Growth Theory*, ch. 3.

**Setting (continuous time, Malthusian regime).** A region has land
`R > 0`. Output per person is `y = A (L/R)^{−α}` with `α > 0` the land
share (Kremer writes `Y = A p^{α_K} T^{1−α_K}`, so our `α` is his
`1 − α_K`), and population adjusts instantly so that income sits at
subsistence `ȳ > 0`: `L = R (A/ȳ)^{1/α}` (`pop`). Ideas are produced in
proportion to the number of people: `Ȧ/A = g L` with `g > 0`
(nonrival technology, constant research productivity per person).

A path is a technology level `A` defined on `[0, T)` with `A > 0` and
`Ȧ = g · pop(A) · A` there (`IsPath`; two-sided derivatives on `[0, T)`
are a convenience at `t = 0`; for `T ≤ 0` the condition is empty, so
every result that needs a path assumes a date in `[0, T)`).

**Results.**
* `pop_growth`: population obeys `L̇ = (g/α) L²`, and `growth_rate`:
  `d log L/dt = (g/α) L`, the growth rate of population is proportional
  to its level (Kremer's central time-series prediction);
  `tech_growth`: `d log A/dt = g L`.
* `pop_closed`: `1/L(t) = 1/L(0) − (g/α) t`: hyperbolic growth.
* `finite_time`: every path ends no later than `T* = α/(g L(0))`.
* `exists_path`, `path_unique`: the explicit hyperbolic path exists on
  all of `[0, T*)` from any `A₀ > 0`, and every path coincides with it.
* `tendsto_atTop`: on any path defined up to `T*`, population tends to
  infinity as `t → T*⁻`.
* `larger_region`: Kremer's separated-regions test. Two regions start
  with the same technology; the one with more land has a larger
  population and faster technological progress at every date, and a
  strictly higher technology level at every positive date.

**Deviations.** Instantaneous Malthusian population adjustment;
deterministic; research productivity `Ȧ/A = gL` (the knife-edge that
yields hyperbolic growth); the demographic transition is not modelled.
The results use only `α > 0`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace Econ
namespace Kremer

open Filter Topology Real Set

structure Params where
  α : ℝ
  g : ℝ
  ybar : ℝ
  hα : 0 < α
  hα1 : α < 1
  hg : 0 < g
  hy : 0 < ybar

namespace Params
variable (P : Params)

/-- Malthusian population supported by technology `A` on land `R`. -/
def pop (R A : ℝ) : ℝ := R * (A / P.ybar) ^ (1 / P.α)

/-- Income per person is at subsistence. -/
theorem income_subsistence {R A : ℝ} (hR : 0 < R) (hA : 0 < A) :
    A * (P.pop R A / R) ^ (-P.α) = P.ybar := by
  unfold pop
  have hq : 0 < A / P.ybar := div_pos hA P.hy
  rw [mul_div_cancel_left₀ _ hR.ne', ← rpow_mul hq.le,
    show 1 / P.α * -P.α = -1 by field_simp [P.hα.ne'], rpow_neg_one]
  field_simp

theorem pop_pos {R A : ℝ} (hR : 0 < R) (hA : 0 < A) : 0 < P.pop R A :=
  mul_pos hR (rpow_pos_of_pos (div_pos hA P.hy) _)

/-- Technology recovered from population. -/
theorem tech_of_pop {R A : ℝ} (hR : 0 < R) (hA : 0 < A) :
    A = P.ybar * (P.pop R A / R) ^ P.α := by
  unfold pop
  rw [mul_div_cancel_left₀ _ hR.ne', ← rpow_mul (div_pos hA P.hy).le,
    one_div_mul_cancel P.hα.ne', rpow_one, mul_div_assoc', mul_div_cancel_left₀ _ P.hy.ne']

/-- A Kremer path of technology on `[0, T)` for a region with land `R`. -/
def IsPath (R T : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, 0 < A t ∧ HasDerivAt A (P.g * P.pop R (A t) * A t) t

/-- **Population growth** `L̇ = (g/α) L²`. -/
theorem pop_growth {R T : ℝ} {A : ℝ → ℝ} (h : P.IsPath R T A) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun s => P.pop R (A s)) (P.g / P.α * P.pop R (A t) ^ 2) t := by
  obtain ⟨hA, hd⟩ := h t ht
  have hq : 0 < A t / P.ybar := div_pos hA P.hy
  have := ((hd.div_const P.ybar).rpow_const (p := 1 / P.α) (Or.inl hq.ne')).const_mul R
  refine this.congr_deriv ?_
  rw [rpow_sub_one hq.ne']
  simp only [pop]
  generalize (A t / P.ybar) ^ (1 / P.α) = L
  have := P.hy.ne'; have := P.hα.ne'
  field_simp

/-- **Growth rate proportional to population**: `d log L/dt = (g/α) L`. -/
theorem growth_rate {R T : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (h : P.IsPath R T A) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun s => log (P.pop R (A s))) (P.g / P.α * P.pop R (A t)) t := by
  have hL := P.pop_pos hR (h t ht).1
  refine ((P.pop_growth h ht).log hL.ne').congr_deriv ?_
  field_simp

/-- **Technological progress**: `d log A/dt = g L`. -/
theorem tech_growth {R T : ℝ} {A : ℝ → ℝ} (h : P.IsPath R T A) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun s => log (A s)) (P.g * P.pop R (A t)) t := by
  obtain ⟨hA, hd⟩ := h t ht
  refine (hd.log hA.ne').congr_deriv ?_
  field_simp

/-- **Hyperbolic growth**: `1/L(t) = 1/L(0) − (g/α) t`. -/
theorem pop_closed {R T : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (h : P.IsPath R T A) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    1 / P.pop R (A t) = 1 / P.pop R (A 0) - P.g / P.α * t := by
  set u : ℝ → ℝ := fun s => (P.pop R (A s))⁻¹ + P.g / P.α * s with hu
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivAt u 0 s := by
    intro s hs
    have hL := P.pop_pos hR (h s hs).1
    have key : HasDerivAt u
        (-(P.g / P.α * P.pop R (A s) ^ 2) / P.pop R (A s) ^ 2 + P.g / P.α * 1) s :=
      ((P.pop_growth h hs).inv hL.ne').add ((hasDerivAt_id s).const_mul (P.g / P.α))
    convert key using 1
    rw [neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hL.ne')]
    ring
  have hcont : ContinuousOn u (Icc 0 t) := fun s hs =>
    (hderiv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) t ⟨ht.1, le_rfl⟩
  simp only [hu, mul_zero, add_zero] at this
  rw [one_div, one_div]
  linarith

/-- The explosion date `T* = α/(g L(0))`. -/
def Tstar (L0 : ℝ) : ℝ := P.α / (P.g * L0)

theorem Tstar_pos {L0 : ℝ} (hL : 0 < L0) : 0 < P.Tstar L0 :=
  div_pos P.hα (mul_pos P.hg hL)

/-- **Finite-time explosion**: no path lasts beyond `T*`. -/
theorem finite_time {R T : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (h : P.IsPath R T A) (hT : 0 < T) :
    T ≤ P.Tstar (P.pop R (A 0)) := by
  have hL0 := P.pop_pos hR (h 0 ⟨le_rfl, hT⟩).1
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hmem : P.Tstar (P.pop R (A 0)) ∈ Ico 0 T := ⟨(P.Tstar_pos hL0).le, hlt⟩
  have h1 := P.pop_closed hR h hmem
  have hpos := P.pop_pos hR (h _ hmem).1
  have hk : P.g / P.α * P.Tstar (P.pop R (A 0)) = 1 / P.pop R (A 0) := by
    unfold Tstar; field_simp [P.hα.ne', P.hg.ne']
  rw [hk, sub_self] at h1
  have : 0 < 1 / P.pop R (A (P.Tstar (P.pop R (A 0)))) := by positivity
  linarith

theorem den_pos {L0 t : ℝ} (hL : 0 < L0) (ht : t < P.Tstar L0) :
    0 < 1 - P.g / P.α * L0 * t := by
  unfold Tstar at ht
  rw [lt_div_iff₀ (mul_pos P.hg hL)] at ht
  have : P.g / P.α * L0 * t < 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one P.hα]; linarith
  linarith

/-- The explicit hyperbolic technology path. -/
def path (R A0 : ℝ) (t : ℝ) : ℝ :=
  P.ybar * (P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t) / R) ^ P.α

theorem pop_path {R A0 t : ℝ} (hR : 0 < R) (hA0 : 0 < A0) (ht : t < P.Tstar (P.pop R A0)) :
    P.pop R (P.path R A0 t) = P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t) := by
  have hL := P.pop_pos hR hA0
  have hd := P.den_pos hL ht
  unfold path
  rw [show P.pop R (P.ybar * (P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t) / R) ^ P.α) =
    R * ((P.ybar * (P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t) / R) ^ P.α) / P.ybar) ^
      (1 / P.α) from rfl]
  rw [mul_div_cancel_left₀ _ P.hy.ne', ← rpow_mul (div_pos (div_pos hL hd) hR).le,
    mul_one_div_cancel P.hα.ne', rpow_one]
  field_simp

/-- **Existence**: the hyperbolic path is a Kremer path on `[0, T*)`
starting from any `A₀ > 0`. -/
theorem exists_path {R A0 : ℝ} (hR : 0 < R) (hA0 : 0 < A0) :
    P.IsPath R (P.Tstar (P.pop R A0)) (P.path R A0) ∧ P.path R A0 0 = A0 := by
  have hL := P.pop_pos hR hA0
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_⟩
  · unfold path
    exact mul_pos P.hy (rpow_pos_of_pos (div_pos (div_pos hL (P.den_pos hL ht.2)) hR) _)
  · have hdt := P.den_pos hL ht.2
    have hlin : HasDerivAt (fun s => 1 - P.g / P.α * P.pop R A0 * s)
        (-(P.g / P.α * P.pop R A0)) t := by
      simpa using ((hasDerivAt_id t).const_mul (P.g / P.α * P.pop R A0)).const_sub 1
    have hX : HasDerivAt (fun s => P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * s) / R)
        (P.g / P.α * (P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t)) ^ 2 / R) t := by
      have := ((hasDerivAt_const t (P.pop R A0)).div hlin hdt.ne').div_const R
      refine this.congr_deriv ?_
      have := hdt.ne'; have := P.hα.ne'
      field_simp
      ring
    have hA := (hX.rpow_const (p := P.α)
      (Or.inl (div_pos (div_pos hL hdt) hR).ne')).const_mul P.ybar
    refine hA.congr_deriv ?_
    rw [P.pop_path hR hA0 ht.2]
    simp only [path]
    generalize hXv : P.pop R A0 / (1 - P.g / P.α * P.pop R A0 * t) = X
    have hXp : 0 < X := hXv ▸ div_pos hL hdt
    rw [rpow_sub_one (div_pos hXp hR).ne']
    have := P.hα.ne'; have := hR.ne'
    field_simp
  · unfold path
    simp only [mul_zero, sub_zero, div_one]
    exact (P.tech_of_pop hR hA0).symm

/-- **Uniqueness**: every path coincides with the hyperbolic path. -/
theorem path_unique {R T : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (h : P.IsPath R T A) {t : ℝ}
    (ht : t ∈ Ico 0 T) : A t = P.path R (A 0) t := by
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hA0 := (h 0 ⟨le_rfl, hT⟩).1
  have hL0 := P.pop_pos hR hA0
  have htT : t < P.Tstar (P.pop R (A 0)) := lt_of_lt_of_le ht.2 (P.finite_time hR h hT)
  have hdt := P.den_pos hL0 htT
  have hL := P.pop_pos hR (h t ht).1
  have e := P.pop_closed hR h ht
  have : P.pop R (A t) = P.pop R (A 0) / (1 - P.g / P.α * P.pop R (A 0) * t) := by
    have : 1 / P.pop R (A t) = (1 - P.g / P.α * P.pop R (A 0) * t) / P.pop R (A 0) := by
      rw [e]; field_simp
    rw [one_div, ← inv_div] at this
    exact inv_injective this
  rw [P.tech_of_pop hR (h t ht).1, this]
  rfl

/-- **Explosion**: on any path defined up to `T*`, population tends to
infinity as `t → T*⁻`. -/
theorem tendsto_atTop {R : ℝ} {A : ℝ → ℝ} (hR : 0 < R)
    (h : P.IsPath R (P.Tstar (P.pop R (A 0))) A) (hA0 : 0 < A 0) :
    Tendsto (fun t => P.pop R (A t)) (𝓝[<] (P.Tstar (P.pop R (A 0)))) atTop := by
  have hL := P.pop_pos hR hA0
  set L0 := P.pop R (A 0) with hL0
  have hc : 0 < P.g / P.α * L0 := by have := P.hα; have := P.hg; positivity
  have hT : P.g / P.α * L0 * P.Tstar L0 = 1 := by
    unfold Tstar; field_simp [P.hα.ne', P.hg.ne']
  have hden : Tendsto (fun t => 1 - P.g / P.α * L0 * t) (𝓝[<] (P.Tstar L0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous (fun t => 1 - P.g / P.α * L0 * t) := by fun_prop
      have h2 : Tendsto (fun t => 1 - P.g / P.α * L0 * t) (𝓝[<] (P.Tstar L0))
          (𝓝 (1 - P.g / P.α * L0 * P.Tstar L0)) :=
        (this.tendsto _).mono_left nhdsWithin_le_nhds
      simpa [hT] using h2
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < _)
      show 0 < _
      have := mul_lt_mul_of_pos_left ht hc
      linarith
  have := (tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop hL
  refine this.congr' ?_
  have hTp := P.Tstar_pos hL
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hTp] with t (ht : t < _) ht0
  rw [P.path_unique hR h ⟨ht0.1.le, ht⟩, P.pop_path hR hA0 ht]
  simp only [Function.comp_apply, div_eq_mul_inv, hL0]

/-- **Kremer's separated-regions test**: two regions start with the same
technology `A₀`; the one with more land `R < R'` has a larger population
and faster technological progress (`d log A/dt = g L`) at every date, and a
strictly higher technology level at every positive date. -/
theorem larger_region {R R' T : ℝ} {A A' : ℝ → ℝ} (hR : 0 < R) (hRR : R < R')
    (h : P.IsPath R T A) (h' : P.IsPath R' T A') (h0 : A 0 = A' 0) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    P.pop R (A t) < P.pop R' (A' t) ∧
      HasDerivAt (fun s => log (A s)) (P.g * P.pop R (A t)) t ∧
      HasDerivAt (fun s => log (A' s)) (P.g * P.pop R' (A' t)) t ∧
      P.g * P.pop R (A t) < P.g * P.pop R' (A' t) ∧
      (0 < t → A t < A' t) := by
  have hR' : 0 < R' := hR.trans hRR
  have hT : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have hA0 := (h 0 ⟨le_rfl, hT⟩).1
  set q := (A 0 / P.ybar) ^ (1 / P.α) with hq
  have hqp : 0 < q := rpow_pos_of_pos (div_pos hA0 P.hy) _
  have hp0 : P.pop R (A 0) = R * q := rfl
  have hp0' : P.pop R' (A' 0) = R' * q := by rw [← h0]; rfl
  have hc : 0 < P.g / P.α := div_pos P.hg P.hα
  -- per-acre inverse densities
  have e := P.pop_closed hR h ht
  have e' := P.pop_closed hR' h' ht
  rw [hp0] at e; rw [hp0'] at e'
  have hL := P.pop_pos hR (h t ht).1
  have hL' := P.pop_pos hR' (h' t ht).1
  have hlt : P.pop R (A t) < P.pop R' (A' t) := by
    have : 1 / P.pop R' (A' t) < 1 / P.pop R (A t) := by
      rw [e, e']
      have := one_div_lt_one_div_of_lt (mul_pos hR hqp) (mul_lt_mul_of_pos_right hRR hqp)
      nlinarith [ht.1]
    exact (one_div_lt_one_div hL' hL).mp this
  refine ⟨hlt, P.tech_growth h ht, P.tech_growth h' ht,
    mul_lt_mul_of_pos_left hlt P.hg, fun htp => ?_⟩
  -- technology level: A = ȳ (L/R)^α and R/L(t) = 1/q − (g/α) R t
  have w : R / P.pop R (A t) = 1 / q - P.g / P.α * R * t := by
    rw [div_eq_mul_one_div, e]; field_simp
  have w' : R' / P.pop R' (A' t) = 1 / q - P.g / P.α * R' * t := by
    rw [div_eq_mul_one_div, e']; field_simp
  have hw : R' / P.pop R' (A' t) < R / P.pop R (A t) := by
    rw [w, w']; nlinarith [mul_pos (mul_pos hc (sub_pos.mpr hRR)) htp]
  have hpos : 0 < R' / P.pop R' (A' t) := div_pos hR' hL'
  have hdens : P.pop R (A t) / R < P.pop R' (A' t) / R' := by
    rw [← inv_div, ← inv_div R']
    exact (inv_lt_inv₀ (div_pos hR hL) hpos).mpr hw
  rw [P.tech_of_pop hR (h t ht).1, P.tech_of_pop hR' (h' t ht).1]
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow (div_pos hL hR).le hdens P.hα) P.hy

end Params
end Kremer
end Econ

end
