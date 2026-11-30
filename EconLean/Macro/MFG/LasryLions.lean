/-
# Discrete-time, finite-state mean field games: Lasry–Lions uniqueness

Lasry–Lions, "Mean field games", Japan. J. Math. 2 (2007), Thm 2.4 (the
monotonicity argument); Gomes–Mohr–Souza, "Discrete time, finite state space
mean field games", J. Math. Pures Appl. 93 (2010); Light–Weintraub (2022).

**The game.** A continuum of agents moves on a finite state space `X` over
dates `0, …, T`. The population starts at the distribution `m₀`. A (Markov)
policy `β` picks at each date `t < T` and state `x` a probability vector
`β t x` over next states. Following `β` from `m₀` induces the population flow
`μ^β` (`flow`). An agent in state `x` at date `t < T` pays a control cost
`L t x (β t x)` plus a congestion cost `F t (m t) x` that depends on the
population distribution `m t`, and a terminal cost `G (m T) x` at date `T`.

**Equilibrium** (`IsEquilibrium`): a policy `α` and a distribution path `m`
such that `m` is the flow of `α` (consistency) and `α` minimises the
population's expected cost against `m` among all policies (optimality).
Optimality for every individual state implies this population-level
optimality, so the uniqueness result below also applies to equilibria defined
state by state. Equilibria are symmetric Markov (one row per date and state),
and the game is separable: the control cost `L` does not depend on `m`, as the
Lasry–Lions argument requires.

**Lasry–Lions monotonicity.** `F t` is *monotone* on distributions if
`Σ_x (F t m x - F t m' x)(m x - m' x) ≥ 0`, strictly when `m ≠ m'`
(congestion aversion: crowded states are costlier).

**Results.**
* `flow_isDist`: flows of policies are distribution paths.
* `lasryLions_sum_nonpos`: for any two equilibria, the monotonicity terms
  sum to at most zero (the duality argument).
* `lasryLions` (**uniqueness**): if each `F t` is strictly monotone and `G`
  monotone, any two equilibria have the same distribution at every date
  `t < T`; if `G` is also strictly monotone, at `T` too.
* `lasryLions_common_path`: if `F` and `G` are both strictly monotone, all
  equilibria share one distribution path `m*`, and every equilibrium policy
  is a best response to `m*`; so the equilibrium set is exactly the set of
  best responses to `m*` whose flow is `m*`, and uniqueness of the policy
  reduces to uniqueness of the best response to `m*` (on states with
  positive mass before the horizon; rows elsewhere never affect costs).
* `example₁`: crowd-averse agents on two states, a genuine equilibrium. With
  `G = 0` the terminal distribution is not unique there (everyone may move to
  one state in the last period), which is why `lasryLions_terminal` needs a
  strictly monotone `G`.

**Scope.** Existence (via Kakutani on occupation measures) is in
`MFG/Existence`. Finite horizon, finite states, Markov policies.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Econ

namespace MFG

open Finset

/-- A probability vector on `X`. -/
def IsDist {X : Type*} [Fintype X] (m : X → ℝ) : Prop := (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1

/-- A finite-horizon mean field game on the finite state space `X`. -/
structure Game (X : Type*) [Fintype X] where
  /-- Horizon. -/
  T : ℕ
  /-- Initial distribution. -/
  m₀ : X → ℝ
  /-- Control cost of choosing the next-state probabilities `p` in state `x` at `t`. -/
  L : ℕ → X → (X → ℝ) → ℝ
  /-- Congestion cost at date `t` in state `x` given the distribution `m`. -/
  F : ℕ → (X → ℝ) → X → ℝ
  /-- Terminal cost. -/
  G : (X → ℝ) → X → ℝ
  m₀_dist : IsDist m₀

variable {X : Type*} [Fintype X]

/-- A Markov policy: next-state probabilities at each date and state. -/
abbrev Policy (X : Type*) := ℕ → X → X → ℝ

/-- An admissible policy has probability-vector rows. -/
def Policy.Admissible (β : Policy X) : Prop := ∀ t x, IsDist (β t x)

namespace Game

variable (g : Game X)

/-- The population flow induced by `β` from `m₀`. -/
def flow (β : Policy X) : ℕ → X → ℝ
  | 0 => g.m₀
  | t + 1 => fun x' => ∑ x, flow β t x * β t x x'

theorem flow_isDist {β : Policy X} (hβ : β.Admissible) (t : ℕ) : IsDist (g.flow β t) := by
  induction t with
  | zero => exact g.m₀_dist
  | succ t ih =>
    refine ⟨fun x' => sum_nonneg fun x _ => mul_nonneg (ih.1 x) ((hβ t x).1 x'), ?_⟩
    show ∑ x', ∑ x, g.flow β t x * β t x x' = 1
    rw [sum_comm]
    simp_rw [← mul_sum, (hβ t _).2, mul_one]
    exact ih.2

/-- Total control cost of the population following `β`. -/
noncomputable def controlCost (β : Policy X) : ℝ :=
  ∑ t ∈ range g.T, ∑ x, g.flow β t x * g.L t x (β t x)

/-- Expected congestion and terminal cost of a population flow `μ` facing the
distribution path `m`. -/
noncomputable def envCost (μ m : ℕ → X → ℝ) : ℝ :=
  ∑ t ∈ range g.T, ∑ x, μ t x * g.F t (m t) x + ∑ x, μ g.T x * g.G (m g.T) x

/-- Expected total cost of the population following `β` against the
distribution path `m`. -/
noncomputable def cost (β : Policy X) (m : ℕ → X → ℝ) : ℝ :=
  g.controlCost β + g.envCost (g.flow β) m

/-- A mean field equilibrium: consistency and optimality. -/
structure IsEquilibrium (α : Policy X) (m : ℕ → X → ℝ) : Prop where
  admissible : α.Admissible
  consistent : ∀ t ≤ g.T, m t = g.flow α t
  optimal : ∀ β : Policy X, β.Admissible → g.cost α m ≤ g.cost β m

/-- `F` is monotone on distributions (Lasry–Lions). -/
def Monotone' (F : (X → ℝ) → X → ℝ) : Prop :=
  ∀ m m', IsDist m → IsDist m' → 0 ≤ ∑ x, (F m x - F m' x) * (m x - m' x)

/-- `F` is strictly monotone on distributions. -/
def StrictMonotone' (F : (X → ℝ) → X → ℝ) : Prop :=
  ∀ m m', IsDist m → IsDist m' → m ≠ m' → 0 < ∑ x, (F m x - F m' x) * (m x - m' x)

theorem envCost_congr {μ μ' m : ℕ → X → ℝ} (h : ∀ t ≤ g.T, μ t = μ' t) :
    g.envCost μ m = g.envCost μ' m := by
  unfold envCost
  rw [h g.T le_rfl]
  congr 1
  exact sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht).le]

/-- **The Lasry–Lions duality inequality.** For two equilibria `(α, m)` and
`(α', m')` the monotonicity terms sum to at most zero. -/
theorem lasryLions_sum_nonpos {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') :
    ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) ≤ 0 := by
  have h1 := h.optimal α' h'.admissible
  have h2 := h'.optimal α h.admissible
  unfold cost at h1 h2
  rw [g.envCost_congr (μ := g.flow α) (μ' := m) fun t ht => (h.consistent t ht).symm,
    g.envCost_congr (μ := g.flow α') (μ' := m') fun t ht => (h'.consistent t ht).symm] at h1
  rw [g.envCost_congr (μ := g.flow α) (μ' := m) fun t ht => (h.consistent t ht).symm,
    g.envCost_congr (μ := g.flow α') (μ' := m') fun t ht => (h'.consistent t ht).symm] at h2
  have key : ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) =
      (g.envCost m m - g.envCost m' m) + (g.envCost m' m' - g.envCost m m') := by
    unfold envCost
    rw [show ∀ a b c d e f g h : ℝ, (a + b) - (c + d) + ((e + f) - (g + h)) =
      (a - c + (e - g)) + (b - d + (f - h)) from fun _ _ _ _ _ _ _ _ => by ring]
    congr 1
    · rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    · rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
  rw [key]
  linarith

/-- **Lasry–Lions uniqueness.** If every `F t` is strictly monotone and `G` is
monotone on distributions, two equilibria have the same distribution at every
date before the horizon. -/
theorem lasryLions {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : Monotone' g.G) :
    ∀ t < g.T, m t = m' t := by
  have hd : ∀ t ≤ g.T, IsDist (m t) ∧ IsDist (m' t) := fun t ht =>
    ⟨(h.consistent t ht) ▸ g.flow_isDist h.admissible t,
      (h'.consistent t ht) ▸ g.flow_isDist h'.admissible t⟩
  have hsum := g.lasryLions_sum_nonpos h h'
  have hGnn := hG _ _ (hd g.T le_rfl).1 (hd g.T le_rfl).2
  have hnn : ∀ t ∈ range g.T,
      0 ≤ ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) := fun t ht => by
    have ht' := (mem_range.1 ht).le
    by_cases heq : m t = m' t
    · simp [heq]
    · exact (hF t (mem_range.1 ht) _ _ (hd t ht').1 (hd t ht').2 heq).le
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm (by linarith) (sum_nonneg hnn))
  intro t ht
  by_contra heq
  have := hF t ht _ _ (hd t ht.le).1 (hd t ht.le).2 heq
  rw [hzero t (mem_range.2 ht)] at this
  exact lt_irrefl _ this

/-- With a strictly monotone terminal cost the terminal distributions agree too. -/
theorem lasryLions_terminal {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, Monotone' (g.F t)) (hG : StrictMonotone' g.G) :
    m g.T = m' g.T := by
  have hd : ∀ t ≤ g.T, IsDist (m t) ∧ IsDist (m' t) := fun t ht =>
    ⟨(h.consistent t ht) ▸ g.flow_isDist h.admissible t,
      (h'.consistent t ht) ▸ g.flow_isDist h'.admissible t⟩
  have hsum := g.lasryLions_sum_nonpos h h'
  have hnn : 0 ≤ ∑ t ∈ range g.T,
      ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) :=
    sum_nonneg fun t ht => hF t (mem_range.1 ht) _ _ (hd t (mem_range.1 ht).le).1
      (hd t (mem_range.1 ht).le).2
  by_contra heq
  have := hG _ _ (hd g.T le_rfl).1 (hd g.T le_rfl).2 heq
  linarith

/-- **A common equilibrium path.** If every `F t` (`t < T`) and `G` are strictly
monotone, any two equilibria have the same distribution path up to the
horizon, and the second equilibrium's policy `α'` is a best response to the
first's path `m` (swap the two equilibria for the other direction). -/
theorem lasryLions_common_path {α α' : Policy X} {m m' : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (h' : g.IsEquilibrium α' m') (hF : ∀ t < g.T, StrictMonotone' (g.F t))
    (hG : StrictMonotone' g.G) :
    (∀ t ≤ g.T, m t = m' t) ∧ ∀ γ : Policy X, γ.Admissible → g.cost α' m ≤ g.cost γ m := by
  have hFm : ∀ t < g.T, Monotone' (g.F t) := fun t ht m m' hm hm' => by
    by_cases heq : m = m'
    · simp [heq]
    · exact (hF t ht m m' hm hm' heq).le
  have hGm : Monotone' g.G := fun m m' hm hm' => by
    by_cases heq : m = m'
    · simp [heq]
    · exact (hG m m' hm hm' heq).le
  have hm : ∀ t ≤ g.T, m t = m' t := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · exact g.lasryLions h h' hF hGm t ht
    · exact g.lasryLions_terminal h h' hFm hG
  -- the environment costs only see `m t` for `t ≤ T`
  have henv : ∀ β : Policy X, g.cost β m = g.cost β m' := fun β => by
    unfold cost envCost
    rw [hm g.T le_rfl]
    congr 2
    exact sum_congr rfl fun t ht => by rw [hm t (mem_range.1 ht).le]
  refine ⟨hm, fun γ hγ => ?_⟩
  rw [henv, henv]
  exact h'.optimal γ hγ

end Game

/-- Crowd-averse agents on two states, free movement, two periods: congestion
cost `m(x)`, no control or terminal cost, uniform initial distribution. -/
noncomputable def example₁ : Game (Fin 2) where
  T := 2
  m₀ := fun _ => 1 / 2
  L := fun _ _ _ => 0
  F := fun _ m x => m x
  G := fun _ _ => 0
  m₀_dist := ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Staying put. -/
def stay : Policy (Fin 2) := fun _ x x' => if x = x' then 1 else 0

theorem stay_admissible : stay.Admissible := fun _ x =>
  ⟨fun x' => by unfold stay; split_ifs <;> norm_num, by
    fin_cases x <;> simp [stay]⟩

theorem example₁_flow_stay (t : ℕ) : example₁.flow stay t = fun _ => 1 / 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x'
    show ∑ x, example₁.flow stay t x * stay t x x' = 1 / 2
    rw [ih]
    fin_cases x' <;> simp [stay]

/-- In `example₁`, staying put with the uniform distribution is an equilibrium,
and congestion costs are strictly monotone (so the distribution path is unique
before the horizon). -/
theorem example₁_equilibrium :
    example₁.IsEquilibrium stay (fun _ _ => 1 / 2) ∧ ∀ t, Game.StrictMonotone' (example₁.F t) := by
  refine ⟨⟨stay_admissible, fun t _ => (example₁_flow_stay t).symm, fun β hβ => ?_⟩, ?_⟩
  · -- every admissible policy has the same cost `T/2`
    have hc : ∀ γ : Policy (Fin 2), γ.Admissible →
        example₁.cost γ (fun _ _ => 1 / 2) = 1 := fun γ hγ => by
      unfold Game.cost Game.controlCost Game.envCost
      have h0 := (example₁.flow_isDist hγ 0).2
      have h1 := (example₁.flow_isDist hγ 1).2
      simp only [example₁, mul_zero, sum_const_zero, add_zero] at h0 h1 ⊢
      simp only [sum_range_succ, sum_range_zero, zero_add, ← sum_mul, h0, h1]
      norm_num
    rw [hc _ stay_admissible, hc _ hβ]
  · intro t m m' _ _ hne
    simp only [example₁]
    have : ∃ x, m x ≠ m' x := by
      by_contra hc; exact hne (funext fun x => not_not.1 fun h => hc ⟨x, h⟩)
    obtain ⟨x, hx⟩ := this
    have hpos : 0 < (m x - m' x) * (m x - m' x) := mul_self_pos.2 (sub_ne_zero.2 hx)
    exact lt_of_lt_of_le hpos (single_le_sum (f := fun x => (m x - m' x) * (m x - m' x))
      (fun _ _ => mul_self_nonneg _) (mem_univ x))

end MFG

end Econ
