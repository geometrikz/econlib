/-
# Deficit finance and the inflation Laffer curve: dynamics

Sargent and Wallace (1981, 1987); Ljungqvist and Sargent, *Recursive
Macroeconomic Theory* (the Laffer-curve example with linear money demand in
the chapter on fiscal-monetary theories of inflation); Marcet and Sargent
(1989) for the contrast under adaptive learning, where the low-inflation
steady state is the stable one (not formalized).

**Setting.** Real balances `m_t = M_t/p_t` satisfy the linear demand
`m_t = γ₁ − γ₂ π_t`, where `π_t = p_{t+1}/p_t` is gross inflation, and the
government finances a constant real deficit `g > 0` by printing money,
`(M_t − M_{t−1})/p_t = g`, i.e. `m_t − m_{t−1}/π_{t−1} = g`. Eliminating
`m` gives the inflation dynamics `π_{t+1} = F(π_t)` with
`F(π) = (γ₁ + γ₂ − g − γ₁/π)/γ₂`. An equilibrium is a path with
`π_t > 0`, `m_t > g` (equivalently `γ₂ π_t < γ₁ − g`), and
`π_{t+1} = F(π_t)` (`IsEq`). The condition `m_t > g` is the date-`t`
budget constraint with a positive price level: at `t = 0`,
`p₀ = M₋₁/(m₀ − g)` with a given `M₋₁ > 0`; for `t ≥ 1` it is implied by
the dynamics. The initial inflation rate `π₀` is not pinned down by the
equilibrium conditions; each admissible `π₀` determines `p₀` from `M₋₁`.

We assume `0 < g < γ₁ − γ₂` and that the deficit is below the peak of the
steady-state Laffer curve, `4γ₁γ₂ < (γ₁ + γ₂ − g)²` (`Params`). Given the
peak condition, `g < γ₁ − γ₂` amounts to `γ₂ < γ₁`; it rules out spurious
roots with negative real balances.

**Results.**
* `fixed_iff`: there are exactly two positive stationary inflation rates, the roots
  `πL < πH` of `γ₂π² − (γ₁ + γ₂ − g)π + γ₁ = 0`; `one_lt_πL`, `πL_lt_πH`,
  `πH_lt'`: `1 < πL < πH` and `γ₂ πH < γ₁ − g`, so both are equilibria.
* `sub_eq`: `F(π) − π = −(π − πL)(π − πH)/π`; `deriv_F`: `F′(πL) = πH/πL > 1`
  and `0 < F′(πH) = πL/πH < 1`: the low-inflation steady state is locally
  unstable, the high-inflation one locally stable.
* `isEq_iff`: the equilibria are exactly the orbits of `F` from
  `π₀ ∈ [πL, (γ₁ − g)/γ₂)`; `πL_le_of_isEq` rules out `π₀ < πL`; `isEq_orbit_of`, `orbit_injective`:
  distinct initial rates give distinct equilibria, a continuum.
* `tendsto_πH`: every equilibrium other than the stationary one at `πL`
  converges to the **high-inflation** steady state.
* `comparative_statics`: a larger deficit raises `πL` but lowers `πH`
  (the "wrong side of the Laffer curve" perversity). This compares steady
  states; the dynamics above select `πH`.

**Deviations.** Perfect foresight; constant deficit; linear money demand.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

noncomputable section

namespace Econ
namespace LafferDynamics

open Filter Topology

structure Params where
  γ1 : ℝ
  γ2 : ℝ
  g : ℝ
  hγ2 : 0 < γ2
  hg : 0 < g
  hg1 : g < γ1 - γ2
  hdisc : 4 * γ1 * γ2 < (γ1 + γ2 - g) ^ 2

namespace Params
variable (P : Params)

def b : ℝ := P.γ1 + P.γ2 - P.g
def disc : ℝ := P.b ^ 2 - 4 * P.γ1 * P.γ2

/-- The inflation map. -/
def F (π : ℝ) : ℝ := (P.b - P.γ1 / π) / P.γ2

def πL : ℝ := (P.b - Real.sqrt P.disc) / (2 * P.γ2)
def πH : ℝ := (P.b + Real.sqrt P.disc) / (2 * P.γ2)

/-- Equilibrium paths of gross inflation. -/
def IsEq (π : ℕ → ℝ) : Prop :=
  ∀ t, 0 < π t ∧ P.γ2 * π t < P.γ1 - P.g ∧ π (t + 1) = P.F (π t)

/-- The orbit of `F` from `π₀`. -/
def orbit (π0 : ℝ) : ℕ → ℝ
  | 0 => π0
  | t + 1 => P.F (orbit π0 t)

theorem γ1_pos : 0 < P.γ1 := by linarith [P.hg, P.hg1, P.hγ2]
theorem b_pos : 0 < P.b := by unfold b; linarith [P.hg1, P.hγ2]
theorem disc_pos : 0 < P.disc := by unfold disc b; linarith [P.hdisc]
theorem sqrt_sq : Real.sqrt P.disc ^ 2 = P.disc := Real.sq_sqrt P.disc_pos.le
theorem sqrt_pos : 0 < Real.sqrt P.disc := Real.sqrt_pos.2 P.disc_pos
theorem sqrt_lt_b : Real.sqrt P.disc < P.b := by
  rw [Real.sqrt_lt' P.b_pos]; unfold disc; nlinarith [P.γ1_pos, P.hγ2]

theorem πL_lt_πH : P.πL < P.πH := by
  unfold πL πH; have := P.sqrt_pos; have := P.hγ2
  rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith

theorem πL_pos : 0 < P.πL := by
  unfold πL; have := P.sqrt_lt_b; exact div_pos (by linarith) (by linarith [P.hγ2])

theorem πH_pos : 0 < P.πH := P.πL_pos.trans P.πL_lt_πH

theorem sum_roots : P.πL + P.πH = P.b / P.γ2 := by
  unfold πL πH; have := P.hγ2.ne'; field_simp; ring

theorem prod_roots : P.πL * P.πH = P.γ1 / P.γ2 := by
  unfold πL πH; have := P.hγ2.ne'
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) this]
  have h := P.sqrt_sq
  have hd : P.disc = P.b ^ 2 - 4 * P.γ1 * P.γ2 := rfl
  linear_combination (-P.γ2) * h + (-P.γ2) * hd

theorem one_lt_πL : 1 < P.πL := by
  unfold πL
  rw [lt_div_iff₀ (by linarith [P.hγ2])]
  have h1 : 0 < P.b - 2 * P.γ2 := by unfold b; linarith [P.hg1]
  have h2 : Real.sqrt P.disc < P.b - 2 * P.γ2 := by
    rw [Real.sqrt_lt' h1]; unfold disc b; nlinarith [P.hg, P.hγ2]
  linarith

theorem πH_lt : P.γ2 * P.πH < P.γ1 := by
  have h := P.prod_roots
  have hγ := P.hγ2
  have : P.γ2 * (P.πL * P.πH) = P.γ1 := by rw [h]; field_simp
  nlinarith [mul_pos (mul_pos hγ P.πH_pos) (sub_pos.2 P.one_lt_πL)]

theorem πH_lt' : P.γ2 * P.πH < P.γ1 - P.g := by
  have hs := P.sum_roots; have hp := P.prod_roots; have hγ := P.hγ2
  have hH := P.πH_pos; have hl := P.πH_lt
  have hsum : P.γ2 * (P.πL + P.πH) = P.b := by rw [hs]; field_simp
  have hprod : P.γ2 * (P.πL * P.πH) = P.γ1 := by rw [hp]; field_simp
  have q : P.γ2 * P.πH ^ 2 - P.b * P.πH + P.γ1 = 0 := by
    rw [← hsum, ← hprod]; ring
  have hb : P.b = P.γ1 + P.γ2 - P.g := rfl
  nlinarith

/-- `F(π) − π = −(π − πL)(π − πH)/π`. -/
theorem sub_eq {π : ℝ} (hπ : π ≠ 0) : P.F π - π = -((π - P.πL) * (π - P.πH)) / π := by
  have hs := P.sum_roots; have hp := P.prod_roots; have hγ := P.hγ2.ne'
  unfold F
  rw [eq_div_iff hπ]
  have e1 : (π - P.πL) * (π - P.πH) = π ^ 2 - (P.πL + P.πH) * π + P.πL * P.πH := by ring
  rw [e1, hs, hp]; field_simp; ring

/-- **The two steady states.** -/
theorem fixed_iff {π : ℝ} (hπ : 0 < π) : P.F π = π ↔ π = P.πL ∨ π = P.πH := by
  rw [← sub_eq_zero, P.sub_eq hπ.ne', div_eq_zero_iff, neg_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hπ.ne'
  · intro h; exact Or.inl h

theorem F_strictMonoOn : StrictMonoOn P.F (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold F
  apply div_lt_div_of_pos_right _ P.hγ2
  have : P.γ1 / y < P.γ1 / x := div_lt_div_of_pos_left P.γ1_pos hx hxy
  linarith

theorem hasDerivAt_F {π : ℝ} (hπ : π ≠ 0) : HasDerivAt P.F (P.γ1 / (P.γ2 * π ^ 2)) π := by
  have h := HasDerivAt.div_const (HasDerivAt.const_sub P.b
    (HasDerivAt.const_mul P.γ1 (hasDerivAt_inv hπ))) P.γ2
  have e : P.F = fun x => (P.b - P.γ1 * x⁻¹) / P.γ2 := by
    funext x; unfold F; rw [div_eq_mul_inv P.γ1]
  rw [e]; convert h using 1; have := P.hγ2.ne'; field_simp

/-- **Local stability**: `F′(πL) = πH/πL > 1`, `0 < F′(πH) = πL/πH < 1`. -/
theorem deriv_F :
    deriv P.F P.πL = P.πH / P.πL ∧ 1 < P.πH / P.πL ∧
      deriv P.F P.πH = P.πL / P.πH ∧ 0 < P.πL / P.πH ∧ P.πL / P.πH < 1 := by
  have hp := P.prod_roots; have hγ := P.hγ2.ne'; have hL := P.πL_pos.ne'; have hH := P.πH_pos.ne'
  have hγ1 : P.γ1 = P.γ2 * (P.πL * P.πH) := by rw [hp]; field_simp
  refine ⟨?_, (one_lt_div P.πL_pos).2 P.πL_lt_πH, ?_, div_pos P.πL_pos P.πH_pos,
    (div_lt_one P.πH_pos).2 P.πL_lt_πH⟩
  · rw [(P.hasDerivAt_F hL).deriv, hγ1]; field_simp
  · rw [(P.hasDerivAt_F hH).deriv, hγ1]; field_simp

theorem F_πL : P.F P.πL = P.πL := (P.fixed_iff P.πL_pos).2 (Or.inl rfl)
theorem F_πH : P.F P.πH = P.πH := (P.fixed_iff P.πH_pos).2 (Or.inr rfl)

theorem continuousAt_F {π : ℝ} (hπ : π ≠ 0) : ContinuousAt P.F π :=
  (P.hasDerivAt_F hπ).continuousAt

/-- A positive limit of an orbit is a steady state. -/
theorem limit_fixed {π0 ℓ : ℝ} (hℓ : 0 < ℓ) (h : Tendsto (P.orbit π0) atTop (𝓝 ℓ)) :
    P.F ℓ = ℓ := by
  have h1 : Tendsto (fun t => P.orbit π0 (t + 1)) atTop (𝓝 ℓ) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t => P.F (P.orbit π0 t)) atTop (𝓝 (P.F ℓ)) :=
    (P.continuousAt_F hℓ.ne').tendsto.comp h
  exact tendsto_nhds_unique h2 h1

/-- Orbits starting in `(πL, πH]` increase to `πH`. -/
theorem orbit_low {π0 : ℝ} (h0 : P.πL < π0) (h1 : π0 ≤ P.πH) :
    (∀ t, P.πL < P.orbit π0 t ∧ P.orbit π0 t ≤ P.πH) ∧ Monotone (P.orbit π0) ∧
      Tendsto (P.orbit π0) atTop (𝓝 P.πH) := by
  have inv : ∀ t, P.πL < P.orbit π0 t ∧ P.orbit π0 t ≤ P.πH := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      have hp : 0 < P.orbit π0 t := P.πL_pos.trans ih.1
      refine ⟨?_, ?_⟩
      · show P.πL < P.F (P.orbit π0 t)
        rw [← P.F_πL]; exact P.F_strictMonoOn P.πL_pos hp ih.1
      · show P.F (P.orbit π0 t) ≤ P.πH
        rw [← P.F_πH]; exact P.F_strictMonoOn.monotoneOn hp P.πH_pos ih.2
  have step : ∀ t, P.orbit π0 t ≤ P.orbit π0 (t + 1) := by
    intro t
    have hp : 0 < P.orbit π0 t := P.πL_pos.trans (inv t).1
    show P.orbit π0 t ≤ P.F (P.orbit π0 t)
    have := P.sub_eq hp.ne'
    have : 0 ≤ -((P.orbit π0 t - P.πL) * (P.orbit π0 t - P.πH)) / P.orbit π0 t := by
      apply div_nonneg _ hp.le
      have := (inv t).1; have := (inv t).2; nlinarith
    linarith
  have hmono : Monotone (P.orbit π0) := monotone_nat_of_le_succ step
  have hbdd : BddAbove (Set.range (P.orbit π0)) := ⟨P.πH, by rintro _ ⟨t, rfl⟩; exact (inv t).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set ℓ := ⨆ t, P.orbit π0 t
  have hℓ0 : π0 ≤ ℓ := le_ciSup hbdd 0
  have hℓ : P.F ℓ = ℓ := P.limit_fixed (by linarith [P.πL_pos]) hlim
  rcases (P.fixed_iff (by linarith [P.πL_pos])).1 hℓ with h | h
  · exact absurd h (by linarith)
  · exact ⟨inv, hmono, h ▸ hlim⟩

/-- Orbits starting above `πH` decrease to `πH`. -/
theorem orbit_high {π0 : ℝ} (h0 : P.πH < π0) :
    (∀ t, P.πH ≤ P.orbit π0 t ∧ P.orbit π0 t ≤ π0) ∧ Antitone (P.orbit π0) ∧
      Tendsto (P.orbit π0) atTop (𝓝 P.πH) := by
  have lower : ∀ t, P.πH ≤ P.orbit π0 t := by
    intro t
    induction t with
    | zero => exact h0.le
    | succ t ih =>
      show P.πH ≤ P.F (P.orbit π0 t)
      rw [← P.F_πH]; exact P.F_strictMonoOn.monotoneOn P.πH_pos (P.πH_pos.trans_le ih) ih
  have step : ∀ t, P.orbit π0 (t + 1) ≤ P.orbit π0 t := by
    intro t
    have hp : 0 < P.orbit π0 t := P.πH_pos.trans_le (lower t)
    show P.F (P.orbit π0 t) ≤ P.orbit π0 t
    have := P.sub_eq hp.ne'
    have : -((P.orbit π0 t - P.πL) * (P.orbit π0 t - P.πH)) / P.orbit π0 t ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hp.le
      have := lower t; have := P.πL_lt_πH; nlinarith
    linarith
  have hanti : Antitone (P.orbit π0) := antitone_nat_of_succ_le step
  have hbdd : BddBelow (Set.range (P.orbit π0)) := ⟨P.πH, by rintro _ ⟨t, rfl⟩; exact lower t⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set ℓ := ⨅ t, P.orbit π0 t
  have hℓ0 : P.πH ≤ ℓ := le_ciInf lower
  have hℓ : P.F ℓ = ℓ := P.limit_fixed (by linarith [P.πH_pos]) hlim
  rcases (P.fixed_iff (by linarith [P.πH_pos])).1 hℓ with h | h
  · exact absurd h (by linarith [P.πL_lt_πH])
  · refine ⟨fun t => ⟨lower t, ?_⟩, hanti, h ▸ hlim⟩
    exact hanti (Nat.zero_le t)

theorem orbit_πL (t : ℕ) : P.orbit P.πL t = P.πL := by
  induction t with
  | zero => rfl
  | succ t ih => show P.F (P.orbit P.πL t) = P.πL; rw [ih, P.F_πL]

theorem isEq_orbit {π : ℕ → ℝ} (h : P.IsEq π) : π = P.orbit (π 0) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [(h t).2.2, ih]; rfl

/-- **No equilibrium starts below `πL`.** -/
theorem πL_le_of_isEq {π : ℕ → ℝ} (h : P.IsEq π) : P.πL ≤ π 0 := by
  by_contra hlt
  push Not at hlt
  have hb := P.b_pos
  -- the path decreases
  have dec : ∀ t, π t < P.πL ∧ π (t + 1) ≤ π t := by
    intro t
    induction t with
    | zero =>
      refine ⟨hlt, ?_⟩
      have hp := (h 0).1
      rw [(h 0).2.2]
      have := P.sub_eq hp.ne'
      have : -((π 0 - P.πL) * (π 0 - P.πH)) / π 0 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hp.le
        have := P.πL_lt_πH; nlinarith
      linarith
    | succ t ih =>
      have hlt' : π (t + 1) < P.πL := lt_of_le_of_lt ih.2 ih.1
      refine ⟨hlt', ?_⟩
      have hp := (h (t + 1)).1
      rw [(h (t + 1)).2.2]
      have := P.sub_eq hp.ne'
      have : -((π (t + 1) - P.πL) * (π (t + 1) - P.πH)) / π (t + 1) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hp.le
        have := P.πL_lt_πH; nlinarith
      linarith
  -- positivity of the next period bounds the path below by γ₁/b
  have lowb : ∀ t, P.γ1 / P.b < π t := by
    intro t
    have hp := (h t).1
    have hnext := (h (t + 1)).1
    rw [(h t).2.2] at hnext
    unfold F at hnext
    have : 0 < P.b - P.γ1 / π t := by
      have := (div_pos_iff.1 hnext).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2 P.hγ2.le))
      exact this
    rw [div_lt_iff₀ hb]
    rw [sub_pos, div_lt_iff₀ hp] at this; linarith
  have hanti : Antitone π := antitone_nat_of_succ_le fun t => (dec t).2
  have hbdd : BddBelow (Set.range π) := ⟨P.γ1 / P.b, by rintro _ ⟨t, rfl⟩; exact (lowb t).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set ℓ := ⨅ t, π t
  have hℓ0 : P.γ1 / P.b ≤ ℓ := le_ciInf fun t => (lowb t).le
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (div_pos P.γ1_pos hb) hℓ0
  have hℓle : ℓ ≤ π 0 := ciInf_le hbdd 0
  have heq := P.isEq_orbit h
  rw [heq] at hlim
  have hℓ := P.limit_fixed hℓpos hlim
  rcases (P.fixed_iff hℓpos).1 hℓ with h' | h'
  · linarith
  · linarith [P.πL_lt_πH]

/-- **Characterization of equilibria**: a continuum indexed by `π₀ ∈ [πL, (γ₁ − g)/γ₂)`. -/
theorem isEq_iff {π : ℕ → ℝ} :
    P.IsEq π ↔ P.πL ≤ π 0 ∧ P.γ2 * π 0 < P.γ1 - P.g ∧ π = P.orbit (π 0) := by
  constructor
  · intro h; exact ⟨P.πL_le_of_isEq h, (h 0).2.1, P.isEq_orbit h⟩
  · rintro ⟨h0, h1, he⟩
    rw [he]
    set π0 := π 0
    have bounds : ∀ t, P.πL ≤ P.orbit π0 t ∧ P.orbit π0 t ≤ max π0 P.πH := by
      rcases h0.lt_or_eq with hlt | heq
      · by_cases hH : π0 ≤ P.πH
        · intro t; have := ((P.orbit_low hlt hH).1 t); exact ⟨this.1.le, this.2.trans (le_max_right _ _)⟩
        · push Not at hH
          intro t; have := ((P.orbit_high hH).1 t)
          exact ⟨(P.πL_lt_πH.le.trans this.1), this.2.trans (le_max_left _ _)⟩
      · intro t; rw [← heq, P.orbit_πL]; exact ⟨le_rfl, heq ▸ le_max_left _ _⟩
    have hmax : P.γ2 * max π0 P.πH < P.γ1 - P.g := by
      rcases le_total π0 P.πH with h | h
      · rw [max_eq_right h]; exact P.πH_lt'
      · rw [max_eq_left h]; exact h1
    intro t
    refine ⟨P.πL_pos.trans_le (bounds t).1, ?_, rfl⟩
    calc P.γ2 * P.orbit π0 t ≤ P.γ2 * max π0 P.πH :=
          mul_le_mul_of_nonneg_left (bounds t).2 P.hγ2.le
      _ < P.γ1 - P.g := hmax

theorem isEq_orbit_of {π0 : ℝ} (h0 : P.πL ≤ π0) (h1 : P.γ2 * π0 < P.γ1 - P.g) :
    P.IsEq (P.orbit π0) := P.isEq_iff.2 ⟨h0, h1, rfl⟩

/-- Distinct initial inflation rates give distinct paths. -/
theorem orbit_injective : Function.Injective P.orbit := fun _ _ h => congrFun h 0

/-- **Convergence to the high-inflation steady state**: every equilibrium
other than the stationary one at `πL` converges to `πH`. -/
theorem tendsto_πH {π : ℕ → ℝ} (h : P.IsEq π) (hne : π 0 ≠ P.πL) :
    Tendsto π atTop (𝓝 P.πH) := by
  have hL : P.πL < π 0 := lt_of_le_of_ne (P.πL_le_of_isEq h) (Ne.symm hne)
  rw [P.isEq_orbit h]
  by_cases hH : π 0 ≤ P.πH
  · exact (P.orbit_low hL hH).2.2
  · exact (P.orbit_high (not_le.1 hH)).2.2

theorem πL_eq : P.πL = 2 * P.γ1 / (P.b + Real.sqrt P.disc) := by
  have hp := P.prod_roots
  have hH : P.πH = (P.b + Real.sqrt P.disc) / (2 * P.γ2) := rfl
  have hpos : 0 < P.b + Real.sqrt P.disc := by linarith [P.b_pos, P.sqrt_pos]
  have hγ := P.hγ2.ne'
  rw [eq_div_iff hpos.ne']
  have : P.πL * P.πH * (2 * P.γ2) = P.γ1 / P.γ2 * (2 * P.γ2) := by rw [hp]
  rw [hH] at this; field_simp at this ⊢; linarith

end Params

/-- **Comparative statics in the deficit**: with the same money demand, a
larger deficit raises the low and lowers the high stationary inflation rate. -/
theorem comparative_statics (P Q : Params) (h1 : P.γ1 = Q.γ1) (h2 : P.γ2 = Q.γ2) (hg : P.g < Q.g) :
    P.πL < Q.πL ∧ Q.πH < P.πH := by
  have hb : Q.b < P.b := by unfold Params.b; rw [h1, h2]; linarith
  have hd : Q.disc < P.disc := by
    unfold Params.disc; rw [h1, h2]; nlinarith [Q.b_pos, P.b_pos]
  have hs : Real.sqrt Q.disc < Real.sqrt P.disc := Real.sqrt_lt_sqrt Q.disc_pos.le hd
  constructor
  · rw [P.πL_eq, Q.πL_eq, h1]
    apply div_lt_div_of_pos_left (by linarith [Q.γ1_pos]) (by linarith [Q.b_pos, Q.sqrt_pos])
    linarith
  · unfold Params.πH; rw [h2]
    apply div_lt_div_of_pos_right _ (by linarith [Q.hγ2])
    linarith

end LafferDynamics
end Econ

end
