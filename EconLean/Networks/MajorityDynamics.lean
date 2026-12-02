/-
# Threshold (majority) dynamics on symmetric networks: cycles of length at most two

References. E. Goles and J. Olivos (1980), "Periodic Behaviour of Generalized Threshold
Functions", *Discrete Mathematics* 30(2); S. Poljak and M. Sůra (1983), "On Periodical
Behaviour in Societies with Symmetric Influences", *Combinatorica* 3(1) (cited
descriptively; result numbers not checked).

**Setting.** A finite society `V`; each agent holds an opinion `x i : Bool`, coded as
`s (x i) = ±1`. Influences are symmetric integer weights `A i j = A j i` (signs allowed,
self-weights allowed) and agent `i` has an integer threshold `θ i`. All agents update
simultaneously: `step A θ x i = true` iff the weighted opinion around `i`,
`field A x i = ∑ j, A i j * s (x j)`, exceeds `θ i`. Majority dynamics on a graph is the
case `A` = adjacency matrix and `θ = 0`.

**Results.**
* `lyap_diff`: for the Goles–Olivos energy `lyap A θ x y` of consecutive states, one step
  changes it by `-∑ i, (s (x'' i) - s (x i)) * (field A x' i - θ i)` where
  `x' = step x`, `x'' = step x'`; each summand is `≥ 0` (`term_nonneg`), so the energy
  never increases (`lyap_le`, no tie condition needed).
* `lyap_strict`: if no agent is ever exactly at its threshold (`NoTies`), the energy
  strictly falls unless `x'' = x`.
* `eventually_period_two_of_noTies`: under `NoTies`, from every initial state the
  dynamics reaches a fixed point or a 2-cycle: there is `T` with `x (t + 2) = x t` for
  all `t ≥ T`. Longer cycles never occur.
* `eventually_period_two` (Goles–Olivos, Poljak–Sůra): the same with no tie condition,
  since doubling the weights and using the odd threshold `2θ + 1` gives the same dynamics
  without ties (`step_double`, `noTies_double`).
* `majority_period_two`: in particular majority dynamics on any finite graph (ties go to
  `false`). The rule where tied agents keep their opinion is also covered by
  `eventually_period_two`, with weights `2 · adjacency + identity` and `θ = 0`.

Weights and thresholds are integers; the length of the transient is not bounded here.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Econ

namespace MajorityDynamics

open Finset

variable {V : Type*} [Fintype V]

/-- Opinions as `±1`. -/
def s (b : Bool) : ℤ := if b then 1 else -1

/-- Weighted opinion around agent `i`. -/
def field (A : V → V → ℤ) (x : V → Bool) (i : V) : ℤ := ∑ j, A i j * s (x j)

/-- Simultaneous threshold update. -/
def step (A : V → V → ℤ) (θ : V → ℤ) (x : V → Bool) (i : V) : Bool :=
  decide (θ i < field A x i)

/-- The Goles–Olivos energy of a pair of consecutive states. -/
def lyap (A : V → V → ℤ) (θ : V → ℤ) (x y : V → Bool) : ℤ :=
  -(∑ i, ∑ j, A i j * s (y i) * s (x j)) + ∑ i, θ i * (s (y i) + s (x i))

/-- No agent is ever exactly at its threshold. -/
def NoTies (A : V → V → ℤ) (θ : V → ℤ) : Prop := ∀ x i, field A x i ≠ θ i

theorem lyap_diff (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i) (x : V → Bool) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) - lyap A θ x (step A θ x) =
      -∑ i, (s (step A θ (step A θ x) i) - s (x i)) * (field A (step A θ x) i - θ i) := by
  set y := step A θ x
  set z := step A θ y
  have swap : (∑ i, ∑ j, A i j * s (y i) * s (x j)) = ∑ i, ∑ j, A i j * s (x i) * s (y j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hA]; ring
  unfold lyap
  rw [swap]
  have e : ∀ i, (s (z i) - s (x i)) * (field A y i - θ i) =
      (∑ j, A i j * s (z i) * s (y j)) - (∑ j, A i j * s (x i) * s (y j))
        - θ i * (s (z i) + s (y i)) + θ i * (s (y i) + s (x i)) := by
    intro i
    unfold field
    rw [mul_sub, sub_mul, sub_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    have : ∀ j, s (z i) * (A i j * s (y j)) - s (x i) * (A i j * s (y j)) =
        A i j * s (z i) * s (y j) - A i j * s (x i) * s (y j) := fun j => by ring
    simp_rw [this]
    ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib]
  ring

theorem term_nonneg (A : V → V → ℤ) (θ : V → ℤ) (x y : V → Bool) (i : V) :
    0 ≤ (s (step A θ y i) - s (x i)) * (field A y i - θ i) := by
  unfold step s
  by_cases h : θ i < field A y i
  · simp only [h, decide_true, ↓reduceIte]
    cases x i
    · simp; nlinarith
    · simp
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    push Not at h
    cases x i
    · simp
    · simp; nlinarith

theorem lyap_le (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i) (x : V → Bool) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) ≤ lyap A θ x (step A θ x) := by
  have := lyap_diff A θ hA x
  have hs := sum_nonneg fun i (_ : i ∈ univ) => term_nonneg A θ x (step A θ x) i
  linarith

theorem lyap_strict (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hθ : NoTies A θ) (x : V → Bool) (hx : step A θ (step A θ x) ≠ x) :
    lyap A θ (step A θ x) (step A θ (step A θ x)) < lyap A θ x (step A θ x) := by
  have hd := lyap_diff A θ hA x
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hpos : 0 < ∑ i, (s (step A θ (step A θ x) i) - s (x i)) *
      (field A (step A θ x) i - θ i) := by
    refine sum_pos' (fun j _ => term_nonneg A θ x _ j) ⟨i, mem_univ _, ?_⟩
    have hne := hθ (step A θ x) i
    have hz : step A θ (step A θ x) i = decide (θ i < field A (step A θ x) i) := rfl
    rw [hz] at hi ⊢
    generalize field A (step A θ x) i = f at hi hne ⊢
    unfold s
    by_cases h : θ i < f
    · simp only [h, decide_true] at hi ⊢
      cases hxi : x i
      · simp; linarith
      · simp_all
    · simp only [h, decide_false] at hi ⊢
      have h' : f < θ i := lt_of_le_of_ne (not_lt.mp h) hne
      cases hxi : x i
      · simp_all
      · simp; linarith
  linarith

/-- Without ties, symmetric threshold dynamics end in a fixed point or a cycle of length
two. -/
theorem eventually_period_two_of_noTies [DecidableEq V] (A : V → V → ℤ) (θ : V → ℤ)
    (hA : ∀ i j, A i j = A j i) (hθ : NoTies A θ) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → (step A θ)^[t + 2] x₀ = (step A θ)^[t] x₀ := by
  set F := step A θ
  obtain ⟨⟨a, b⟩, -, hmin⟩ := exists_min_image (univ : Finset ((V → Bool) × (V → Bool)))
    (fun p => lyap A θ p.1 p.2) univ_nonempty
  have hm : ∀ x y, lyap A θ a b ≤ lyap A θ x y := fun x y => hmin (x, y) (mem_univ _)
  let P : ℕ → ℤ := fun t => lyap A θ (F^[t] x₀) (F^[t + 1] x₀)
  have hP : ∀ t, P (t + 1) ≤ P t ∧ (F^[t + 2] x₀ ≠ F^[t] x₀ → P (t + 1) < P t) := by
    intro t
    have e1 : F^[t + 1] x₀ = F (F^[t] x₀) := Function.iterate_succ_apply' _ _ _
    have e2 : F^[t + 2] x₀ = F (F (F^[t] x₀)) := by
      rw [Function.iterate_succ_apply', e1]
    simp only [P, e1, e2]
    exact ⟨lyap_le A θ hA _, lyap_strict A θ hA hθ _⟩
  have hstop : ∃ T, F^[T + 2] x₀ = F^[T] x₀ := by
    by_contra hne
    push Not at hne
    have hdec : ∀ t, P t ≤ P 0 - t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := (hP t).2 (hne t)
        push_cast
        linarith
    have h1 := hdec ((P 0 - lyap A θ a b).toNat + 1)
    have h2 := hm (F^[(P 0 - lyap A θ a b).toNat + 1] x₀)
      (F^[(P 0 - lyap A θ a b).toNat + 1 + 1] x₀)
    have h3 := Int.self_le_toNat (P 0 - lyap A θ a b)
    simp only [P] at h1
    push_cast at h1
    linarith
  obtain ⟨T, hT⟩ := hstop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have key : ∀ k, F^[T + k + 2] x₀ = F^[T + k] x₀ := by
    intro k
    induction k with
    | zero => simpa using hT
    | succ k ih =>
      rw [show T + (k + 1) + 2 = (T + k + 2) + 1 by omega, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' F]
      rfl
  exact key k

/-- Doubling weights and using the odd threshold `2θ + 1` gives the same dynamics. -/
theorem step_double (A : V → V → ℤ) (θ : V → ℤ) :
    step (fun i j => 2 * A i j) (fun i => 2 * θ i + 1) = step A θ := by
  funext x i
  have hf : field (fun i j => 2 * A i j) x i = 2 * field A x i := by
    unfold field
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold step
  rw [hf]
  congr 1
  apply propext
  dsimp only
  omega

theorem noTies_double (A : V → V → ℤ) (θ : V → ℤ) :
    NoTies (fun i j => 2 * A i j) (fun i => 2 * θ i + 1) := by
  intro x i
  have hf : field (fun i j => 2 * A i j) x i = 2 * field A x i := by
    unfold field
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hf]
  dsimp only
  omega

/-- **Goles–Olivos / Poljak–Sůra.** Synchronous threshold dynamics with symmetric integer
weights end, from every initial state, in a fixed point or a cycle of length two. -/
theorem eventually_period_two [DecidableEq V] (A : V → V → ℤ) (θ : V → ℤ)
    (hA : ∀ i j, A i j = A j i) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → (step A θ)^[t + 2] x₀ = (step A θ)^[t] x₀ := by
  have h := eventually_period_two_of_noTies (fun i j => 2 * A i j) (fun i => 2 * θ i + 1)
    (fun i j => by rw [hA]) (noTies_double A θ) x₀
  rwa [step_double] at h

/-- **Majority dynamics on a graph** (adopt `true` iff strictly more neighbours hold
`true` than `false`) ends in a fixed point or a 2-cycle. -/
theorem majority_period_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → (step (fun i j => if G.Adj i j then 1 else 0) 0)^[t + 2] x₀ =
      (step (fun i j => if G.Adj i j then 1 else 0) 0)^[t] x₀ :=
  eventually_period_two _ _ (fun i j => by simp only [G.adj_comm]) x₀

end MajorityDynamics

end Econ
