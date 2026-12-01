/-
# Best-shot network games with unknown neighbours: action falls with degree

References. A. Galeotti, S. Goyal, M. O. Jackson, F. Vega-Redondo and L. Yariv
(2010), "Network Games", *Review of Economic Studies* 77(1) (incomplete
information about the network; monotonicity of equilibrium actions in degree;
the best-shot public good game is one of their examples) (cited descriptively;
result numbers not checked against the text).

**Setting.** Each agent knows only its own degree `k`. Each of its neighbours
independently takes the action (provides the public good) with probability `p`.
In the **best-shot** game an agent who acts gets `1 - c` (`0 < c < 1` is the
cost), and an agent who does not act gets `1` if some neighbour acts and `0`
otherwise, i.e. `1 - (1 - p) ^ k` in expectation.

A **symmetric equilibrium** is a mixed strategy `σ k ∈ [0, 1]` (probability of
acting at degree `k`) such that `p = ∑_{k ∈ D} w k σ k` is the probability that a
random neighbour acts, where `w` is the (finite) degree distribution of a
neighbour, supported on `D ⊆ {1, 2, …}`, and whenever `σ k > 0` acting is
optimal at degree `k`, and whenever `σ k < 1` not acting is optimal.

**Results.**
* `p_pos`, `p_le_one`, `p_lt_one`: in every equilibrium `0 < p < 1`.
* `antitone`: equilibrium actions are non-increasing in degree
  (`k ≤ k' → σ k' ≤ σ k`).
* `full_of_lt`: if an agent of degree `k'` acts with positive probability,
  every agent of smaller degree acts for sure.
* `mixed_unique`: at most one degree mixes strictly. Together with
  `antitone`: a threshold strategy (act below some degree, mix at most at one
  degree, do not act above it).
* `example_isEquilibrium`: the notion is not vacuous: if every neighbour has
  degree 1, acting with probability `1 - c` at degree 1 (and for sure at
  degree 0, never at degree ≥ 2) is an equilibrium with `p = 1 - c`.
Existence of an equilibrium is not formalized here.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkGames

open Finset

/-- Expected payoff of acting (cost `c`). -/
def actPayoff (c : ℝ) : ℝ := 1 - c

/-- Expected payoff of not acting at degree `k` when each neighbour acts with
probability `p`. -/
def idlePayoff (p : ℝ) (k : ℕ) : ℝ := 1 - (1 - p) ^ k

/-- A symmetric equilibrium of the best-shot game with cost `c` and neighbour-degree
distribution `w` on `D`: strategy `σ`, induced neighbour action probability `p`. -/
structure IsEquilibrium (c : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (σ : ℕ → ℝ) (p : ℝ) :
    Prop where
  nonneg : ∀ k, 0 ≤ σ k
  le_one : ∀ k, σ k ≤ 1
  prob : p = ∑ k ∈ D, w k * σ k
  act : ∀ k, 0 < σ k → idlePayoff p k ≤ actPayoff c
  idle : ∀ k, σ k < 1 → actPayoff c ≤ idlePayoff p k

variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ} {σ : ℕ → ℝ} {p : ℝ}

theorem p_pos (hc : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1)
    (h : IsEquilibrium c D w σ p) : 0 < p := by
  have hp0 : 0 ≤ p := by
    rw [h.prob]
    exact sum_nonneg fun k hk => mul_nonneg (hw k hk) (h.nonneg k)
  rcases hp0.lt_or_eq with hp | hp
  · exact hp
  exfalso
  have hall : ∀ k, σ k = 1 := by
    intro k
    by_contra hk
    have := h.idle k (lt_of_le_of_ne (h.le_one k) hk)
    simp only [actPayoff, idlePayoff, ← hp, sub_zero, one_pow, sub_self] at this
    linarith
  have : p = 1 := by
    rw [h.prob, ← hsum]
    exact sum_congr rfl fun k _ => by rw [hall k, mul_one]
  linarith

theorem p_le_one (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1)
    (h : IsEquilibrium c D w σ p) : p ≤ 1 := by
  rw [h.prob, ← hsum]
  exact sum_le_sum fun k hk => mul_le_of_le_one_right (hw k hk) (h.le_one k)

theorem p_lt_one (hc : 0 < c) (hD : ∀ k ∈ D, 1 ≤ k) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p) : p < 1 := by
  by_contra hp
  have hle : p ≤ 1 := p_le_one hw hsum h
  have hp1 : p = 1 := le_antisymm hle (not_lt.1 hp)
  have hzero : ∀ k ∈ D, σ k = 0 := by
    intro k hk
    by_contra hne
    have := h.act k (lt_of_le_of_ne (h.nonneg k) (Ne.symm hne))
    simp only [actPayoff, idlePayoff, hp1, sub_self] at this
    rw [zero_pow (by have := hD k hk; omega)] at this
    linarith
  have : p = 0 := by
    rw [h.prob]
    exact sum_eq_zero fun k hk => by rw [hzero k hk, mul_zero]
  linarith

/-- **Smaller degrees act for sure** once a larger degree acts with positive probability. -/
theorem full_of_lt (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hkk : k < k') (hpos : 0 < σ k') : σ k = 1 := by
  have hp0 := p_pos hc1 hw hsum h
  have hp1 := p_lt_one hc0 hD hw hsum h
  have hlt : (1 - p) ^ k' < (1 - p) ^ k :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hkk
  have ha := h.act k' hpos
  simp only [actPayoff, idlePayoff] at ha
  by_contra hne
  have hi := h.idle k (lt_of_le_of_ne (h.le_one k) hne)
  simp only [actPayoff, idlePayoff] at hi
  linarith

/-- **Equilibrium actions are non-increasing in degree.** -/
theorem antitone (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hkk : k ≤ k') : σ k' ≤ σ k := by
  rcases hkk.lt_or_eq with hlt | rfl
  · rcases (h.nonneg k').lt_or_eq with hpos | hz
    · rw [full_of_lt hc0 hc1 hD hw hsum h hlt hpos]
      exact h.le_one k'
    · rw [← hz]
      exact h.nonneg k
  · exact le_rfl

/-- **At most one degree mixes strictly** (threshold equilibrium). -/
theorem mixed_unique (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (h : IsEquilibrium c D w σ p)
    {k k' : ℕ} (hk : 0 < σ k ∧ σ k < 1) (hk' : 0 < σ k' ∧ σ k' < 1) : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hlt
  · exact absurd (full_of_lt hc0 hc1 hD hw hsum h hlt hk'.1) hk.2.ne
  · exact heq
  · exact absurd (full_of_lt hc0 hc1 hD hw hsum h hlt hk.1) hk'.2.ne

/-- **An equilibrium**: every neighbour has degree `1`. -/
theorem example_isEquilibrium (hc0 : 0 < c) (hc1 : c < 1) :
    IsEquilibrium c {1} (fun _ => 1)
      (fun k => if k = 0 then 1 else if k = 1 then 1 - c else 0) (1 - c) := by
  refine ⟨fun k => ?_, fun k => ?_, by simp, fun k hk => ?_, fun k hk => ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · simp only [actPayoff, idlePayoff, sub_sub_cancel]
    rcases Nat.lt_trichotomy k 1 with h | rfl | h
    · obtain rfl : k = 0 := by omega
      simp only [pow_zero]
      linarith
    · simp
    · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte] at hk
      exact absurd hk (lt_irrefl _)
  · simp only [actPayoff, idlePayoff, sub_sub_cancel]
    rcases Nat.lt_trichotomy k 1 with h | rfl | h
    · obtain rfl : k = 0 := by omega
      simp at hk
    · simp
    · have : c ^ k ≤ c := pow_le_of_le_one hc0.le hc1.le (by omega)
      linarith

end NetworkGames

end Econ
