/-
# Asynchronous threshold (majority) dynamics converge to a stable state

References. J. J. Hopfield (1982), "Neural Networks and Physical Systems with Emergent
Collective Computational Abilities", *PNAS* 79(8); E. Goles, F. Fogelman-Soulié and
D. Pellegrin (1985), "Decreasing Energy Functions as a Tool for Studying Threshold
Networks", *Discrete Applied Mathematics* 12(3) (cited descriptively; result numbers not
checked).

**Setting.** As in `Networks/MajorityDynamics.lean`: opinions `x i : Bool` coded as
`s (x i) = ±1`, symmetric integer weights `A`, integer thresholds `θ`, and the threshold
rule `step A θ x i = decide (θ i < field A x i)`. Now agents revise *one at a time*: a
schedule `σ : ℕ → V` names who revises at each date, and `traj A θ σ x₀` is the resulting
path (`upd`: only agent `σ t` changes, to its threshold response).

**Results.**
* `energy_update`: when agent `i` switches from `s (x i)` to `s b`, writing
  `d = s b - s (x i)`, the energy `energy A θ x = -∑ A s s + 2 ∑ θ s` changes by
  `-2 d (field A x i - θ i) - d² A i i`.
* `energy_strict`: with nonnegative self-weights and no ties, every actual revision
  strictly lowers the energy.
* `async_converges`: with symmetric weights and nonnegative self-weights (`A i i ≥ 0`),
  every schedule leads to a state that never changes again: `∃ T, ∀ t ≥ T,
  traj t = traj T`. No tie condition is needed (doubling trick of `step_double`).
* `async_stable`: if moreover the schedule is fair (every agent revises infinitely
  often), the limit state is stable: every agent already plays its threshold response
  (`step A θ x = x`).
* `async_majority`: in particular asynchronous majority dynamics on any finite graph
  (ties go to `false`, an agent does not count itself) reaches a stable state under any
  fair schedule (and settles under every schedule by `async_converges`). The
  keep-opinion-on-ties rule is the case of weights `2 · adjacency + identity`.
* `selfInhibit_never_settles`: nonnegative self-weights cannot be dropped: a single agent
  with self-weight `-1` flips at every revision forever.

Weights and thresholds are integers (rationals reduce to this by scaling); no bound on
the number of revisions is stated.
-/
module

public import EconLean.Networks.MajorityDynamics
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

namespace Econ

namespace MajorityDynamics

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Agent `i` revises to its threshold response; everyone else keeps their opinion. -/
def upd (A : V → V → ℤ) (θ : V → ℤ) (i : V) (x : V → Bool) : V → Bool :=
  Function.update x i (step A θ x i)

/-- The path under the revision schedule `σ`. -/
def traj (A : V → V → ℤ) (θ : V → ℤ) (σ : ℕ → V) (x₀ : V → Bool) : ℕ → V → Bool
  | 0 => x₀
  | t + 1 => upd A θ (σ t) (traj A θ σ x₀ t)

omit [DecidableEq V] in
/-- The Hopfield energy (times two). -/
def energy (A : V → V → ℤ) (θ : V → ℤ) (x : V → Bool) : ℤ :=
  -(∑ j, ∑ k, A j k * s (x j) * s (x k)) + 2 * ∑ j, θ j * s (x j)

omit [Fintype V] in
theorem s_update (x : V → Bool) (i : V) (b : Bool) (j : V) :
    s (Function.update x i b j) = s (x j) + if j = i then s b - s (x i) else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem energy_update (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (x : V → Bool) (i : V) (b : Bool) :
    energy A θ (Function.update x i b) - energy A θ x =
      -2 * (s b - s (x i)) * (field A x i - θ i) - (s b - s (x i)) ^ 2 * A i i := by
  unfold energy field
  simp_rw [s_update]
  set d := s b - s (x i)
  have hq : ∀ j k, A j k * (s (x j) + if j = i then d else 0) *
      (s (x k) + if k = i then d else 0) =
      A j k * s (x j) * s (x k) + (if k = i then A j k * s (x j) * d else 0) +
        (if j = i then A j k * d * s (x k) else 0) +
          (if j = i then if k = i then A j k * d * d else 0 else 0) := by
    intro j k
    split_ifs <;> ring
  have hl : ∀ j, θ j * (s (x j) + if j = i then d else 0) =
      θ j * s (x j) + if j = i then θ j * d else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [hq, hl, sum_add_distrib]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hsym : ∑ j, A j i * s (x j) = ∑ j, A i j * s (x j) :=
    sum_congr rfl fun j _ => by rw [hA]
  have h1 : ∑ j, A j i * s (x j) * d = d * ∑ j, A i j * s (x j) := by
    rw [← hsym, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ k, A i k * d * s (x k) = d * ∑ j, A i j * s (x j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

theorem energy_strict (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (hθ : NoTies A θ) (x : V → Bool) (i : V)
    (hx : upd A θ i x ≠ x) : energy A θ (upd A θ i x) < energy A θ x := by
  have he := energy_update A θ hA x i (step A θ x i)
  have hne : step A θ x i ≠ x i := by
    intro h; apply hx; unfold upd; rw [h]; exact Function.update_eq_self i x
  have ht := hθ x i
  have hsq : 0 ≤ (s (step A θ x i) - s (x i)) ^ 2 * A i i := mul_nonneg (sq_nonneg _) (hd i)
  have key : 0 < (s (step A θ x i) - s (x i)) * (field A x i - θ i) := by
    unfold step at hne ⊢
    generalize field A x i = f at hne ht ⊢
    unfold s
    by_cases h : θ i < f
    · simp only [h, decide_true] at hne ⊢
      cases hxi : x i
      · simp; linarith
      · simp_all
    · simp only [h, decide_false] at hne ⊢
      have h' : f < θ i := lt_of_le_of_ne (not_lt.mp h) ht
      cases hxi : x i
      · simp_all
      · simp; linarith
  unfold upd
  linarith

theorem energy_le (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (hθ : NoTies A θ) (x : V → Bool) (i : V) :
    energy A θ (upd A θ i x) ≤ energy A θ x := by
  by_cases hx : upd A θ i x = x
  · rw [hx]
  · exact (energy_strict A θ hA hd hθ x i hx).le

theorem upd_double (A : V → V → ℤ) (θ : V → ℤ) :
    upd (fun i j => 2 * A i j) (fun i => 2 * θ i + 1) = upd A θ := by
  funext i x
  unfold upd
  rw [step_double]

theorem traj_double (A : V → V → ℤ) (θ : V → ℤ) :
    traj (fun i j => 2 * A i j) (fun i => 2 * θ i + 1) = traj A θ := by
  funext σ x₀ t
  induction t with
  | zero => rfl
  | succ t ih => simp only [traj, ih, upd_double]

theorem async_converges_of_noTies (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (hθ : NoTies A θ) (σ : ℕ → V) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → traj A θ σ x₀ t = traj A θ σ x₀ T := by
  obtain ⟨a, -, hmin⟩ := exists_min_image (univ : Finset (V → Bool)) (energy A θ)
    univ_nonempty
  let P : ℕ → ℤ := fun t => energy A θ (traj A θ σ x₀ t)
  have hstep : ∀ t, P (t + 1) ≤ P t := fun t => energy_le A θ hA hd hθ _ _
  have hanti : Antitone P := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range P) :=
    ⟨energy A θ a, by rintro _ ⟨t, rfl⟩; exact hmin _ (mem_univ _)⟩
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, P T ≤ P t := by
    obtain ⟨m, ⟨T, rfl⟩, hm⟩ := Int.exists_least_of_bdd
      (P := fun z => z ∈ Set.range P)
      (by obtain ⟨b, hb⟩ := hbdd; exact ⟨b, fun z hz => hb hz⟩) ⟨P 0, 0, rfl⟩
    exact ⟨T, fun t => hm _ ⟨t, rfl⟩⟩
  have hfix : ∀ t, T ≤ t → traj A θ σ x₀ (t + 1) = traj A θ σ x₀ t := by
    intro t ht
    by_contra hne
    have h1 := energy_strict A θ hA hd hθ (traj A θ σ x₀ t) (σ t) hne
    have h2 := hT (t + 1)
    have h3 := hanti ht
    simp only [P, traj] at h1 h2 h3
    linarith
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, hfix _ (by omega), ih (by omega)]

/-- **Asynchronous threshold dynamics converge.** With symmetric integer weights and
nonnegative self-weights, every revision schedule reaches a state that never changes. -/
theorem async_converges (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (σ : ℕ → V) (x₀ : V → Bool) :
    ∃ T, ∀ t, T ≤ t → traj A θ σ x₀ t = traj A θ σ x₀ T := by
  have h := async_converges_of_noTies (fun i j => 2 * A i j) (fun i => 2 * θ i + 1)
    (fun i j => by rw [hA]) (fun i => by have := hd i; omega) (noTies_double A θ) σ x₀
  rwa [traj_double] at h

/-- **Fair schedules converge to a stable state.** -/
theorem async_stable (A : V → V → ℤ) (θ : V → ℤ) (hA : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 ≤ A i i) (σ : ℕ → V) (hfair : ∀ i T, ∃ t, T ≤ t ∧ σ t = i)
    (x₀ : V → Bool) :
    ∃ T, (∀ t, T ≤ t → traj A θ σ x₀ t = traj A θ σ x₀ T) ∧
      step A θ (traj A θ σ x₀ T) = traj A θ σ x₀ T := by
  obtain ⟨T, hT⟩ := async_converges A θ hA hd σ x₀
  refine ⟨T, hT, funext fun i => ?_⟩
  obtain ⟨t, ht, hσ⟩ := hfair i T
  have h1 := hT (t + 1) (by omega)
  have h2 := hT t ht
  simp only [traj, upd, hσ, h2] at h1
  have := congrFun h1 i
  simpa using this

/-- **Asynchronous majority dynamics on a graph** converge under every schedule, to a
stable state when the schedule is fair. -/
theorem async_majority (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V)
    (hfair : ∀ i T, ∃ t, T ≤ t ∧ σ t = i) (x₀ : V → Bool) :
    ∃ T, (∀ t, T ≤ t → traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ t =
        traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T) ∧
      step (fun i j => if G.Adj i j then 1 else 0) 0
          (traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T) =
        traj (fun i j => if G.Adj i j then 1 else 0) 0 σ x₀ T :=
  async_stable _ _ (fun i j => by simp only [G.adj_comm]) (fun i => by simp) σ hfair x₀

/-- **Self-weights must be nonnegative**: one agent with self-weight `-1` and threshold `0`
flips at every revision and never settles. -/
theorem selfInhibit_never_settles :
    ¬ ∃ T, ∀ t, T ≤ t → traj (fun _ _ : Unit => (-1 : ℤ)) 0 (fun _ => ()) (fun _ => true) t =
      traj (fun _ _ : Unit => (-1 : ℤ)) 0 (fun _ => ()) (fun _ => true) T := by
  have hflip : ∀ x : Unit → Bool,
      upd (fun _ _ : Unit => (-1 : ℤ)) 0 () x = fun _ => !x () := by
    intro x
    funext u
    cases u
    unfold upd step field
    cases h : x () <;> simp [s, h]
  rintro ⟨T, hT⟩
  have h := congrFun (hT (T + 1) (by omega)) ()
  simp only [traj, hflip] at h
  cases h' : traj (fun _ _ : Unit => (-1 : ℤ)) 0 (fun _ => ()) (fun _ => true) T () <;>
    simp [h'] at h

end MajorityDynamics

end Econ
