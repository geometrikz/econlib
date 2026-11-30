/-
# Existence of a mean field equilibrium (finite states, finite horizon)

Gomes–Mohr–Souza, "Discrete time, finite state space mean field games",
J. Math. Pures Appl. 93 (2010); Lasry–Lions (2007); Light–Weintraub (2022);
Cardaliaguet's notes on MFG (the relaxed / occupation-measure formulation).

`LasryLions` proves uniqueness of the equilibrium of a finite-state
discrete-time mean field game. This file proves **existence**.

**The lift to occupation measures.** A policy `β` and the initial
distribution `m₀` induce the occupation measures
`ρ_t(x, y) = μ^β_t(x) β_t(x, y)`, the mass moving from `x` to `y` at `t`
(`occOf`). Occupation measures are exactly the nonnegative arrays whose rows
sum to the current marginal (`OccSet`, a compact convex polytope); the
marginals are `μ_0 = m₀`, `μ_{t+1}(y) = Σ_x ρ_t(x, y)` (`marg`). In these
variables the population's cost is
`J(ρ; m) = Σ_{t<T} Σ_x μ_t(x) L_t(x, ρ_t(x, ·)/μ_t(x)) + Σ_{t<T} Σ_x μ_t(x) F_t(m_t)(x) + Σ_x μ_T(x) G(m_T)(x)`
(`liftCost`), with the control term set to `0` where `μ_t(x) = 0`. The
control term is the *perspective* of `L`, so `J(·; m)` is **convex** when each
`L_t(x, ·)` is convex on the simplex, and **continuous** when each `L_t(x, ·)`
is continuous on the simplex (it is then bounded, so the perspective vanishes
continuously as `μ_t(x) → 0`).

**Existence** (`exists_equilibrium`). The best-reply correspondence
`ρ̄ ↦ argmin_{ρ ∈ OccSet} J(ρ; μ(ρ̄))` has nonempty convex values and a
closed graph, so by Kakutani's theorem (`Kakutani.exists_fixedPoint`) it has
a fixed point `ρ*`. The policy `α = ρ*/μ(ρ*)` (`polOf`, any row where the
mass is `0`) has flow `μ(ρ*)` and population cost `J(ρ*; ·)`; every
admissible policy `β` has cost `J(occOf β; ·)`; so `(α, μ(ρ*))` is an
equilibrium in the sense of `IsEquilibrium`.

**Uniqueness** (`exists_unique_path`): with strictly monotone `F_t` and `G`
the equilibrium path is moreover unique (`LasryLions.lasryLions_common_path`).

**Hypotheses.** Each `L_t(x, ·)` is convex and continuous on the probability
simplex; each `F_t` and `G` is continuous as a map `(X → ℝ) → X → ℝ`. These
are stated for all dates and all of `X → ℝ` for simplicity; only dates
`t < T` and continuity on distributions matter, so they are stronger than
necessary. Costs are real-valued, so forbidden transitions (infinite cost)
are not covered. No monotonicity is needed for existence.

**Equilibrium notion.** Equilibrium is in the population (symmetric Markov)
sense of `IsEquilibrium`: the policy minimises the population's expected
cost against the path. At states with positive mass this is individual
optimality; at states the population never reaches the policy's rows are
unrestricted (here `polOf` stays put), so it is weaker than state-by-state
(Bellman) optimality off the equilibrium path.
-/
module

public import EconLean.Macro.MFG.LasryLions
public import EconLean.Foundations.FixedPoint.Kakutani.Convex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace Econ

namespace MFG

open Finset Set Filter Topology

variable {X : Type*} [Fintype X]

namespace Game

variable (g : Game X)

/-- Probability vectors on `X` (the simplex). -/
def distSet (_g : Game X) : Set (X → ℝ) := {p | IsDist p}

theorem isCompact_distSet : IsCompact g.distSet := by
  have hc : IsClosed g.distSet := by
    have e : g.distSet = (⋂ s, {p : X → ℝ | 0 ≤ p s}) ∩ {p | ∑ s, p s = 1} := by
      ext p; simp [distSet, IsDist]
    rw [e]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)
  have hsub : g.distSet ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
    intro p hp s _
    refine ⟨hp.1 s, ?_⟩
    rw [← hp.2]
    exact single_le_sum (f := p) (fun c _ => hp.1 c) (mem_univ s)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hc hsub

/-- Occupation arrays: `ρ t x y` is the mass moving from `x` to `y` at date `t < T`. -/
abbrev Occ (g : Game X) := Fin g.T → X → X → ℝ

/-- The occupation array at a natural-number date (zero from `T` on). -/
def occ (ρ : g.Occ) (t : ℕ) : X → X → ℝ := if h : t < g.T then ρ ⟨t, h⟩ else 0

/-- The marginals of an occupation array: `μ_0 = m₀`, `μ_{t+1}(y) = Σ_x ρ_t(x, y)`. -/
def marg (ρ : g.Occ) : ℕ → X → ℝ
  | 0 => g.m₀
  | t + 1 => fun y => ∑ x, g.occ ρ t x y

/-- **Occupation measures**: nonnegative arrays whose rows sum to the current
marginal. -/
def OccSet : Set g.Occ :=
  {ρ | (∀ t x y, 0 ≤ ρ t x y) ∧ ∀ (t : Fin g.T) x, ∑ y, ρ t x y = g.marg ρ t x}

/-- The perspective of the control cost: `a L_t(x, q / a)`, and `0` if `a = 0`. -/
noncomputable def persp (t : ℕ) (x : X) (a : ℝ) (q : X → ℝ) : ℝ :=
  if a = 0 then 0 else a * g.L t x (fun y => q y / a)

/-- The **population cost in occupation variables** against the path `m`. -/
noncomputable def liftCost (ρ : g.Occ) (m : ℕ → X → ℝ) : ℝ :=
  ∑ t : Fin g.T, ∑ x, g.persp t x (g.marg ρ t x) (ρ t x) + g.envCost (g.marg ρ) m

/-- The occupation measure of a policy: `ρ_t(x, y) = μ^β_t(x) β_t(x, y)`. -/
def occOf (β : Policy X) : g.Occ := fun t x y => g.flow β t x * β t x y

/-- The policy of an occupation measure: `ρ_t(x, ·) / μ_t(x)` where the mass
is positive, and staying put elsewhere. -/
noncomputable def polOf [DecidableEq X] (ρ : g.Occ) : Policy X := fun t x y =>
  if h : t < g.T ∧ g.marg ρ t x ≠ 0 then ρ ⟨t, h.1⟩ x y / g.marg ρ t x
  else if x = y then 1 else 0

/-! ### Marginals -/

theorem occ_fin (ρ : g.Occ) (t : Fin g.T) : g.occ ρ t = ρ t := by
  simp [occ, t.2]

theorem marg_succ_fin (ρ : g.Occ) (t : Fin g.T) (y : X) :
    g.marg ρ (t + 1) y = ∑ x, ρ t x y := by
  simp only [marg, occ_fin]

theorem continuous_occ (t : ℕ) : Continuous fun ρ : g.Occ => g.occ ρ t := by
  unfold occ
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_marg : ∀ t, Continuous fun ρ : g.Occ => g.marg ρ t
  | 0 => continuous_const
  | t + 1 => continuous_pi fun y => continuous_finsetSum _ fun x _ =>
      (continuous_apply y).comp ((continuous_apply x).comp (g.continuous_occ t))

theorem marg_combo (ρ σ : g.Occ) {a b : ℝ} (hab : a + b = 1) :
    ∀ t, g.marg (a • ρ + b • σ) t = a • g.marg ρ t + b • g.marg σ t
  | 0 => by
    show g.m₀ = a • g.m₀ + b • g.m₀
    rw [← add_smul, hab, one_smul]
  | t + 1 => by
    funext y
    simp only [marg, occ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
    · simp

theorem marg_nonneg {ρ : g.Occ} (hρ : ∀ t x y, 0 ≤ ρ t x y) : ∀ t x, 0 ≤ g.marg ρ t x
  | 0, x => g.m₀_dist.1 x
  | t + 1, y => sum_nonneg fun x _ => by
      unfold occ; split_ifs
      · exact hρ _ _ _
      · exact le_rfl

theorem marg_sum {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) : ∀ t ≤ g.T, ∑ x, g.marg ρ t x = 1
  | 0, _ => g.m₀_dist.2
  | t + 1, ht => by
    have h := marg_sum hρ t (by omega)
    have := marg_succ_fin g ρ ⟨t, by omega⟩
    simp only at this
    simp_rw [this]
    rw [sum_comm]
    simp_rw [hρ.2 ⟨t, by omega⟩]
    exact h

theorem row_zero {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) (t : Fin g.T) (x : X)
    (h0 : g.marg ρ t x = 0) (y : X) : ρ t x y = 0 := by
  have hs := hρ.2 t x
  rw [h0] at hs
  exact (sum_eq_zero_iff_of_nonneg fun y _ => hρ.1 t x y).1 hs y (mem_univ y)

/-! ### The occupation polytope -/

theorem convex_occSet : Convex ℝ g.OccSet := by
  intro ρ hρ σ hσ a b ha hb hab
  refine ⟨fun t x y => ?_, fun t x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hρ.1 t x y)) (mul_nonneg hb (hσ.1 t x y))
  · rw [g.marg_combo ρ σ hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hρ.2 t x, hσ.2 t x]

theorem isClosed_occSet : IsClosed g.OccSet := by
  have h1 : IsClosed {ρ : g.Occ | ∀ t x y, 0 ≤ ρ t x y} := by
    have e : {ρ : g.Occ | ∀ t x y, 0 ≤ ρ t x y} = ⋂ t, ⋂ x, ⋂ y, {ρ : g.Occ | 0 ≤ ρ t x y} := by
      ext ρ; simp
    rw [e]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const
        ((continuous_apply y).comp ((continuous_apply x).comp (continuous_apply t)))
  have h2 : IsClosed {ρ : g.Occ | ∀ (t : Fin g.T) x, ∑ y, ρ t x y = g.marg ρ t x} := by
    have e : {ρ : g.Occ | ∀ (t : Fin g.T) x, ∑ y, ρ t x y = g.marg ρ t x} =
        ⋂ t, ⋂ x, {ρ : g.Occ | ∑ y, ρ t x y = g.marg ρ t x} := by
      ext ρ; simp
    rw [e]
    exact isClosed_iInter fun t => isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun y _ =>
        (continuous_apply y).comp ((continuous_apply x).comp (continuous_apply t)))
        ((continuous_apply x).comp (g.continuous_marg t))
  exact h1.inter h2

theorem le_one_of_mem {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) (t : Fin g.T) (x y : X) :
    ρ t x y ≤ 1 := by
  have h1 : ρ t x y ≤ ∑ y', ρ t x y' :=
    single_le_sum (fun y' _ => hρ.1 t x y') (mem_univ y)
  have h2 : g.marg ρ t x ≤ ∑ x', g.marg ρ t x' :=
    single_le_sum (fun x' _ => g.marg_nonneg hρ.1 t x') (mem_univ x)
  rw [hρ.2 t x] at h1
  rw [g.marg_sum hρ t t.2.le] at h2
  linarith

theorem isCompact_occSet : IsCompact g.OccSet := by
  refine Metric.isCompact_of_isClosed_isBounded g.isClosed_occSet ?_
  refine (Metric.isBounded_closedBall (x := (0 : g.Occ)) (r := 1)).subset fun ρ hρ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hρ.1 t x y], g.le_one_of_mem hρ t x y⟩

/-! ### Policies and occupation measures -/

/-- The flow of `β` is the marginal of its occupation measure (up to `T`). -/
theorem marg_occOf (β : Policy X) : ∀ t ≤ g.T, g.marg (g.occOf β) t = g.flow β t
  | 0, _ => rfl
  | t + 1, ht => by
    funext y
    rw [marg_succ_fin g _ ⟨t, by omega⟩]
    rfl

theorem occOf_mem {β : Policy X} (hβ : β.Admissible) : g.occOf β ∈ g.OccSet := by
  refine ⟨fun t x y => mul_nonneg ((g.flow_isDist hβ t).1 x) ((hβ t x).1 y), fun t x => ?_⟩
  rw [g.marg_occOf β t t.2.le]
  simp only [occOf, ← mul_sum, (hβ t x).2, mul_one]

theorem polOf_admissible [DecidableEq X] {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) : (g.polOf ρ).Admissible := by
  intro t x
  by_cases h : t < g.T ∧ g.marg ρ t x ≠ 0
  · have hpos : 0 < g.marg ρ t x := lt_of_le_of_ne (g.marg_nonneg hρ.1 t x) (Ne.symm h.2)
    refine ⟨fun y => ?_, ?_⟩
    · simp only [polOf, dite_eq_left h]
      exact div_nonneg (hρ.1 _ x y) hpos.le
    · simp only [polOf, dite_eq_left h]
      rw [← sum_div, hρ.2 ⟨t, h.1⟩ x]
      exact div_self h.2
  · refine ⟨fun y => ?_, ?_⟩
    · simp only [polOf, dite_eq_right h]; split_ifs <;> norm_num
    · simp only [polOf, dite_eq_right h]
      rw [sum_ite_eq]; simp

/-- Mass times the recovered policy gives back the occupation measure. -/
theorem marg_mul_polOf [DecidableEq X] {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) (t : Fin g.T) (x y : X) :
    g.marg ρ t x * g.polOf ρ t x y = ρ t x y := by
  by_cases h0 : g.marg ρ t x = 0
  · rw [h0, zero_mul, g.row_zero hρ t x h0 y]
  · have h : (t : ℕ) < g.T ∧ g.marg ρ t x ≠ 0 := ⟨t.2, h0⟩
    simp only [polOf, dite_eq_left h]
    field_simp

theorem flow_polOf [DecidableEq X] {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) : ∀ t ≤ g.T, g.flow (g.polOf ρ) t = g.marg ρ t
  | 0, _ => rfl
  | t + 1, ht => by
    funext y
    show ∑ x, g.flow (g.polOf ρ) t x * g.polOf ρ t x y = g.marg ρ (t + 1) y
    rw [flow_polOf hρ t (by omega), marg_succ_fin g ρ ⟨t, by omega⟩]
    exact sum_congr rfl fun x _ => g.marg_mul_polOf hρ ⟨t, by omega⟩ x y

theorem occOf_polOf [DecidableEq X] {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) : g.occOf (g.polOf ρ) = ρ := by
  funext t x y
  show g.flow (g.polOf ρ) t x * g.polOf ρ t x y = ρ t x y
  rw [g.flow_polOf hρ t t.2.le]
  exact g.marg_mul_polOf hρ t x y

/-- **The lifted cost of a policy's occupation measure is its cost.** -/
theorem liftCost_occOf (β : Policy X) (m : ℕ → X → ℝ) :
    g.liftCost (g.occOf β) m = g.cost β m := by
  unfold liftCost cost controlCost
  rw [g.envCost_congr (fun t ht => g.marg_occOf β t ht)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ x, g.flow β t x * g.L t x (β t x))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  rw [g.marg_occOf β t t.2.le]
  unfold persp
  split_ifs with h
  · rw [h, zero_mul]
  · congr 2
    funext y
    simp only [occOf]
    field_simp

/-! ### Convexity and continuity of the lifted cost -/

/-- The control term at a date and state, as a function of the occupation array. -/
noncomputable def ctrl (t : Fin g.T) (x : X) (ρ : g.Occ) : ℝ :=
  g.persp t x (g.marg ρ t x) (ρ t x)

/-- For `ρ ∈ OccSet` with positive mass, the row `ρ_t(x, ·)/μ_t(x)` is a
probability vector. -/
theorem row_mem_simplex {ρ : g.Occ} (hρ : ρ ∈ g.OccSet) (t : Fin g.T) (x : X)
    (h0 : g.marg ρ t x ≠ 0) : (fun y => ρ t x y / g.marg ρ t x) ∈ g.distSet := by
  have hpos : 0 < g.marg ρ t x := lt_of_le_of_ne (g.marg_nonneg hρ.1 t x) (Ne.symm h0)
  refine ⟨fun y => div_nonneg (hρ.1 t x y) hpos.le, ?_⟩
  rw [← sum_div, hρ.2 t x, div_self h0]

theorem convexOn_ctrl (hLconv : ∀ t x, ConvexOn ℝ (g.distSet) (g.L t x)) (t : Fin g.T)
    (x : X) : ConvexOn ℝ g.OccSet (g.ctrl t x) := by
  refine ⟨g.convex_occSet, fun ρ hρ σ hσ a b ha hb hab => ?_⟩
  have hc := g.convex_occSet hρ hσ ha hb hab
  set A := g.marg ρ t x
  set B := g.marg σ t x
  have hA : 0 ≤ A := g.marg_nonneg hρ.1 t x
  have hB : 0 ≤ B := g.marg_nonneg hσ.1 t x
  have hm : g.marg (a • ρ + b • σ) t x = a * A + b * B := by
    rw [g.marg_combo ρ σ hab]; rfl
  have hrow : (a • ρ + b • σ) t x = fun y => a * ρ t x y + b * σ t x y := by
    funext y; simp
  simp only [ctrl, smul_eq_mul]
  rw [hm, hrow]
  unfold persp
  by_cases hS : a * A + b * B = 0
  · -- no mass: both terms vanish
    have haA : a * A = 0 := by nlinarith [mul_nonneg ha hA, mul_nonneg hb hB]
    have hbB : b * B = 0 := by nlinarith [mul_nonneg ha hA, mul_nonneg hb hB]
    rw [ite_eq_left hS]
    have e1 : a * (if A = 0 then 0 else A * g.L t x fun y => ρ t x y / A) = 0 := by
      split_ifs with h
      · ring
      · rcases mul_eq_zero.1 haA with h' | h'
        · rw [h', zero_mul]
        · exact absurd h' h
    have e2 : b * (if B = 0 then 0 else B * g.L t x fun y => σ t x y / B) = 0 := by
      split_ifs with h
      · ring
      · rcases mul_eq_zero.1 hbB with h' | h'
        · rw [h', zero_mul]
        · exact absurd h' h
    rw [e1, e2, add_zero]
  rw [ite_eq_right hS]
  have hSpos : 0 < a * A + b * B :=
    lt_of_le_of_ne (add_nonneg (mul_nonneg ha hA) (mul_nonneg hb hB)) (Ne.symm hS)
  by_cases hA0 : A = 0
  · -- all mass from `σ`
    have hρ0 : ∀ y, ρ t x y = 0 := g.row_zero hρ t x hA0
    have hbB : 0 < b * B := by rw [hA0, mul_zero, zero_add] at hSpos; exact hSpos
    have hB0 : B ≠ 0 := by rintro h; rw [h, mul_zero] at hbB; exact lt_irrefl _ hbB
    have hb0 : b ≠ 0 := by rintro h; rw [h, zero_mul] at hbB; exact lt_irrefl _ hbB
    rw [ite_eq_left hA0, ite_eq_right hB0]
    simp only [hρ0, hA0, mul_zero, zero_add]
    have e : (fun y => b * σ t x y / (b * B)) = fun y => σ t x y / B := by
      funext y; field_simp
    rw [e]; ring_nf; exact le_rfl
  by_cases hB0 : B = 0
  · have hσ0 : ∀ y, σ t x y = 0 := g.row_zero hσ t x hB0
    have haA : 0 < a * A := by rw [hB0, mul_zero, add_zero] at hSpos; exact hSpos
    have ha0 : a ≠ 0 := by rintro h; rw [h, zero_mul] at haA; exact lt_irrefl _ haA
    rw [ite_eq_right hA0, ite_eq_left hB0]
    simp only [hσ0, hB0, mul_zero, add_zero]
    have e : (fun y => a * ρ t x y / (a * A)) = fun y => ρ t x y / A := by
      funext y; field_simp
    rw [e]; ring_nf; exact le_rfl
  · rw [ite_eq_right hA0, ite_eq_right hB0]
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set S := a * A + b * B
    have hw1 : 0 ≤ a * A / S := div_nonneg (mul_nonneg ha hA) hSpos.le
    have hw2 : 0 ≤ b * B / S := div_nonneg (mul_nonneg hb hB) hSpos.le
    have hw : a * A / S + b * B / S = 1 := by rw [← add_div]; exact div_self hS
    have hconv := (hLconv t x).2 (g.row_mem_simplex hρ t x hA0) (g.row_mem_simplex hσ t x hB0)
      hw1 hw2 hw
    have e : (a * A / S) • (fun y => ρ t x y / A) + (b * B / S) • (fun y => σ t x y / B) =
        fun y => (a * ρ t x y + b * σ t x y) / S := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [e, smul_eq_mul, smul_eq_mul] at hconv
    have := mul_le_mul_of_nonneg_left hconv hSpos.le
    have e2 : S * (a * A / S * g.L t x (fun y => ρ t x y / A) +
        b * B / S * g.L t x (fun y => σ t x y / B)) =
        a * (A * g.L t x fun y => ρ t x y / A) + b * (B * g.L t x fun y => σ t x y / B) := by
      field_simp
    rw [e2] at this
    exact this

/-- The control term is continuous on the occupation polytope. -/
theorem continuousOn_ctrl (hLc : ∀ t x, ContinuousOn (g.L t x) (g.distSet)) (t : Fin g.T)
    (x : X) : ContinuousOn (g.ctrl t x) g.OccSet := by
  -- `L t x` is bounded on the simplex
  obtain ⟨C₀, hC₀⟩ := (g.isCompact_distSet.image_of_continuousOn (hLc t x)).isBounded
    |>.exists_norm_le
  set C := max C₀ 0
  have hC : ∀ p ∈ g.distSet, |g.L t x p| ≤ C := fun p hp =>
    (hC₀ _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbound : ∀ ρ ∈ g.OccSet, ‖g.ctrl t x ρ‖ ≤ |g.marg ρ t x| * C := by
    intro ρ hρ
    simp only [ctrl, persp, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hC0
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _ (g.row_mem_simplex hρ t x h)) (abs_nonneg _)
  have hmc : Continuous fun ρ : g.Occ => g.marg ρ t x :=
    (continuous_apply x).comp (g.continuous_marg t)
  intro ρ₀ hρ₀
  by_cases h0 : g.marg ρ₀ t x = 0
  · have hval : g.ctrl t x ρ₀ = 0 := by simp [ctrl, persp, h0]
    rw [ContinuousWithinAt, hval]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
    have : Tendsto (fun ρ : g.Occ => |g.marg ρ t x| * C) (𝓝[g.OccSet] ρ₀)
        (𝓝 (|g.marg ρ₀ t x| * C)) :=
      ((hmc.abs.mul continuous_const).continuousAt).continuousWithinAt
    rwa [h0, abs_zero, zero_mul] at this
  · set V := {ρ : g.Occ | g.marg ρ t x ≠ 0}
    have hV : V ∈ 𝓝 ρ₀ := (isOpen_ne_fun hmc continuous_const).mem_nhds h0
    set row : g.Occ → X → ℝ := fun ρ y => ρ t x y / g.marg ρ t x
    have hrow : ContinuousAt row ρ₀ := by
      refine continuousAt_pi.2 fun y => ?_
      have hnum : Continuous fun ρ : g.Occ => ρ t x y :=
        (continuous_apply y).comp ((continuous_apply x).comp (continuous_apply t))
      exact hnum.continuousAt.div hmc.continuousAt h0
    have hmaps : MapsTo row (g.OccSet ∩ V) (g.distSet) := fun ρ hρ =>
      g.row_mem_simplex hρ.1 t x hρ.2
    have hL : ContinuousWithinAt (fun ρ => g.L t x (row ρ)) (g.OccSet ∩ V) ρ₀ :=
      (hLc t x _ (hmaps ⟨hρ₀, h0⟩)).comp hrow.continuousWithinAt hmaps
    have hprod : ContinuousWithinAt (fun ρ => g.marg ρ t x * g.L t x (row ρ))
        (g.OccSet ∩ V) ρ₀ := hmc.continuousWithinAt.mul hL
    have hcongr : ContinuousWithinAt (g.ctrl t x) (g.OccSet ∩ V) ρ₀ := by
      refine hprod.congr (fun ρ hρ => ?_) ?_
      · simp only [ctrl, persp, ite_eq_right hρ.2, row]
      · simp only [ctrl, persp, ite_eq_right h0, row]
    exact (continuousWithinAt_inter hV).1 hcongr

theorem envCost_combo (ρ σ : g.Occ) {a b : ℝ} (hab : a + b = 1) (m : ℕ → X → ℝ) :
    g.envCost (g.marg (a • ρ + b • σ)) m =
      a * g.envCost (g.marg ρ) m + b * g.envCost (g.marg σ) m := by
  have h := g.marg_combo ρ σ hab
  unfold envCost
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_add,
    mul_sum, mul_assoc]
  ring

/-- **The lifted cost is convex** in the occupation measure. -/
theorem convexOn_liftCost (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x)) (m : ℕ → X → ℝ) :
    ConvexOn ℝ g.OccSet fun ρ => g.liftCost ρ m := by
  refine ⟨g.convex_occSet, fun ρ hρ σ hσ a b ha hb hab => ?_⟩
  have hctrl : ∑ t : Fin g.T, ∑ x, g.ctrl t x (a • ρ + b • σ) ≤
      a * ∑ t : Fin g.T, ∑ x, g.ctrl t x ρ + b * ∑ t : Fin g.T, ∑ x, g.ctrl t x σ := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := (g.convexOn_ctrl hLconv t x).2 hρ hσ ha hb hab
    simpa only [smul_eq_mul] using this
  simp only [smul_eq_mul]
  unfold liftCost
  rw [g.envCost_combo ρ σ hab m]
  change ∑ t : Fin g.T, ∑ x, g.ctrl t x (a • ρ + b • σ) + _ ≤
    a * (∑ t : Fin g.T, ∑ x, g.ctrl t x ρ + _) + b * (∑ t : Fin g.T, ∑ x, g.ctrl t x σ + _)
  linarith

/-- **The lifted cost is jointly continuous** in the occupation measure and
the environment's occupation measure, on the polytope. -/
theorem continuousOn_liftCost (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ContinuousOn (fun p : g.Occ × g.Occ => g.liftCost p.2 (g.marg p.1))
      (g.OccSet ×ˢ g.OccSet) := by
  have hm : ∀ t x, Continuous fun ρ : g.Occ => g.marg ρ t x := fun t x =>
    (continuous_apply x).comp (g.continuous_marg t)
  have hctrl : ContinuousOn (fun p : g.Occ × g.Occ => ∑ t : Fin g.T, ∑ x, g.ctrl t x p.2)
      (g.OccSet ×ˢ g.OccSet) :=
    continuousOn_finsetSum _ fun t _ => continuousOn_finsetSum _ fun x _ =>
      (g.continuousOn_ctrl hLc t x).comp continuousOn_snd fun p hp => hp.2
  have henv : Continuous fun p : g.Occ × g.Occ => g.envCost (g.marg p.2) (g.marg p.1) := by
    unfold envCost
    refine (continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun x _ =>
      ((hm t x).comp continuous_snd).mul ?_).add
      (continuous_finsetSum _ fun x _ => ((hm g.T x).comp continuous_snd).mul ?_)
    · exact (continuous_apply x).comp ((hF t).comp ((g.continuous_marg t).comp continuous_fst))
    · exact (continuous_apply x).comp (hG.comp ((g.continuous_marg g.T).comp continuous_fst))
  exact hctrl.add henv.continuousOn

/-- The best-reply correspondence in occupation variables. -/
def bestReply (ρ' : g.Occ) : Set g.Occ :=
  {ρ | ρ ∈ g.OccSet ∧ ∀ σ ∈ g.OccSet, g.liftCost ρ (g.marg ρ') ≤ g.liftCost σ (g.marg ρ')}

theorem occSet_nonempty [DecidableEq X] : g.OccSet.Nonempty :=
  ⟨g.occOf fun _ x y => if x = y then 1 else 0, g.occOf_mem fun _ x =>
    ⟨fun y => by show (0 : ℝ) ≤ if x = y then 1 else 0; split_ifs <;> norm_num,
      by show ∑ y, (if x = y then (1 : ℝ) else 0) = 1; rw [sum_ite_eq]; simp⟩⟩

/-- **Existence of a mean field equilibrium** (finite states, finite
horizon): if each control cost `L t x` is convex and continuous on the
probability simplex and the congestion costs `F t` and the terminal cost `G`
are continuous, the game has an equilibrium `(α, m)` in the sense of
`IsEquilibrium`. -/
theorem exists_equilibrium (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ∃ α m, g.IsEquilibrium α m := by
  classical
  have hJ := g.continuousOn_liftCost hLc hF hG
  have hslice : ∀ ρ' ∈ g.OccSet, ContinuousOn (fun ρ => g.liftCost ρ (g.marg ρ')) g.OccSet :=
    fun ρ' hρ' => by
      have hc : Continuous fun ρ : g.Occ => ((ρ', ρ) : g.Occ × g.Occ) :=
        continuous_const.prodMk continuous_id
      have := hJ.comp hc.continuousOn (fun ρ hρ => (⟨hρ', hρ⟩ : (ρ', ρ) ∈ g.OccSet ×ˢ g.OccSet))
      exact this
  have hgraph : IsClosed {p : g.Occ × g.Occ | p.1 ∈ g.OccSet ∧ p.2 ∈ g.bestReply p.1} := by
    have e : {p : g.Occ × g.Occ | p.1 ∈ g.OccSet ∧ p.2 ∈ g.bestReply p.1} =
        (g.OccSet ×ˢ g.OccSet) ∩ ⋂ σ : g.OccSet, ((g.OccSet ×ˢ g.OccSet) ∩
          (fun p : g.Occ × g.Occ => g.liftCost σ (g.marg p.1) - g.liftCost p.2 (g.marg p.1)) ⁻¹'
            Ici 0) := by
      ext p
      simp only [bestReply, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter, Set.mem_preimage,
        Set.mem_Ici, sub_nonneg, Subtype.forall]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun σ hσ => ⟨⟨h1, h2⟩, h3 σ hσ⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun σ hσ => (h3 σ hσ).2⟩
    rw [e]
    have hPP : IsClosed (g.OccSet ×ˢ g.OccSet) := g.isClosed_occSet.prod g.isClosed_occSet
    refine hPP.inter (isClosed_iInter fun σ => ?_)
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hPP isClosed_Ici
    refine ContinuousOn.sub ?_ hJ
    have hc : Continuous fun p : g.Occ × g.Occ => ((p.1, (σ : g.Occ)) : g.Occ × g.Occ) :=
      continuous_fst.prodMk continuous_const
    have := hJ.comp hc.continuousOn
      (fun p (hp : p ∈ g.OccSet ×ˢ g.OccSet) =>
        (⟨hp.1, σ.2⟩ : (p.1, (σ : g.Occ)) ∈ g.OccSet ×ˢ g.OccSet))
    exact this
  obtain ⟨ρ, hρ, hfix⟩ := Kakutani.exists_fixedPoint g.convex_occSet g.isCompact_occSet
    g.occSet_nonempty (φ := g.bestReply) (fun _ _ ρ hρ => hρ.1)
    (fun ρ' hρ' => by
      obtain ⟨ρ, hρ, hmin⟩ := g.isCompact_occSet.exists_isMinOn g.occSet_nonempty
        (hslice ρ' hρ')
      exact ⟨ρ, hρ, fun σ hσ => hmin hσ⟩)
    (fun ρ' hρ' => by
      intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
      refine ⟨g.convex_occSet h₁.1 h₂.1 ha hb hab, fun σ hσ => ?_⟩
      have hc := (g.convexOn_liftCost hLconv (g.marg ρ')).2 h₁.1 h₂.1 ha hb hab
      simp only [smul_eq_mul] at hc
      have e1 := mul_le_mul_of_nonneg_left (h₁.2 σ hσ) ha
      have e2 := mul_le_mul_of_nonneg_left (h₂.2 σ hσ) hb
      have e3 : a * g.liftCost σ (g.marg ρ') + b * g.liftCost σ (g.marg ρ') =
          g.liftCost σ (g.marg ρ') := by rw [← add_mul, hab, one_mul]
      exact hc.trans (by linarith))
    hgraph
  refine ⟨g.polOf ρ, g.marg ρ, g.polOf_admissible hρ,
    fun t ht => (g.flow_polOf hρ t ht).symm, fun β hβ => ?_⟩
  rw [← g.liftCost_occOf, ← g.liftCost_occOf, g.occOf_polOf hρ]
  exact hfix.2 _ (g.occOf_mem hβ)

/-- **Existence and uniqueness of the equilibrium path** (Lasry–Lions):
under the hypotheses of `exists_equilibrium`, if moreover every `F t`
(`t < T`) and `G` are strictly monotone on distributions, there is an
equilibrium, and every equilibrium has its distribution path (up to the
horizon). -/
theorem exists_unique_path (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsEquilibrium α m ∧
      ∀ α' m', g.IsEquilibrium α' m' → ∀ t ≤ g.T, m' t = m t := by
  obtain ⟨α, m, h⟩ := g.exists_equilibrium hLc hLconv hF hG
  exact ⟨α, m, h, fun α' m' h' => (g.lasryLions_common_path h' h hFm hGm).1⟩

end Game

end MFG

end Econ
