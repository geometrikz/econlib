/-
# A complements network game with unknown neighbours: action rises with degree

References. A. Galeotti, S. Goyal, M. O. Jackson, F. Vega-Redondo and L. Yariv
(2010), "Network Games", *Review of Economic Studies* 77(1) (with strategic
complements, equilibrium actions are non-decreasing in degree; multiple
equilibria) (cited descriptively; result numbers not checked against the text).

**Setting.** As in `BestShotDegree.lean`, an agent knows only its degree `k`, and
each neighbour independently acts with probability `p = ∑_{k ∈ D} w k σ k`
(`w ≥ 0` on a finite `D`, `∑ w = 1`; `w` is the degree distribution of a
random neighbour, `w k ∝ k P(k)` in GGJVY, and neighbours' degrees are
independent). Here acting is worthwhile only together
with others: an agent who acts gets `1 - c` if some neighbour acts and `-c`
otherwise, i.e. `1 - (1 - p) ^ k - c` in expectation; not acting gets `0`. The
cost satisfies `0 < c < 1`.

**Results.**
* `comp_one_of_lt`: if degree `k` acts with positive probability and `k < k'`, then
  degree `k'` acts for sure.
* `comp_monotone`: equilibrium actions are non-decreasing in degree.
* `comp_mixed_unique`: at most one degree mixes strictly (a threshold strategy).
* `zero_isEquilibrium`, `full_isEquilibrium`: nobody acting (`p = 0`) and every
  agent of positive degree acting (`p = 1`, when `D ⊆ {1, 2, …}`) are both
  equilibria, so equilibria are not unique.

`0 < c < 1` is used throughout: at `p = 1` it is `c < 1` that makes every
positive degree strictly prefer to act. This is one game with complements in
actions and in degree; GGJVY's general monotonicity theorem is not formalized.
-/
module

public import EconLean.Networks.BestShotDegree

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkGames

open Finset

/-- Expected payoff of acting at degree `k` in the complements game (not acting gives `0`). -/
def compPayoff (c p : ℝ) (k : ℕ) : ℝ := 1 - (1 - p) ^ k - c

/-- A symmetric equilibrium of the complements game. -/
structure IsCompEquilibrium (c : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (σ : ℕ → ℝ) (p : ℝ) :
    Prop where
  nonneg : ∀ k, 0 ≤ σ k
  le_one : ∀ k, σ k ≤ 1
  prob : p = ∑ k ∈ D, w k * σ k
  act : ∀ k, 0 < σ k → 0 ≤ compPayoff c p k
  idle : ∀ k, σ k < 1 → compPayoff c p k ≤ 0

variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ} {σ : ℕ → ℝ} {p : ℝ}

lemma comp_p_mem (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1)
    (h : IsCompEquilibrium c D w σ p) : 0 ≤ p ∧ p ≤ 1 := by
  constructor
  · rw [h.prob]
    exact sum_nonneg fun k hk => mul_nonneg (hw k hk) (h.nonneg k)
  · rw [h.prob, ← hsum]
    exact sum_le_sum fun k hk => mul_le_of_le_one_right (hw k hk) (h.le_one k)

/-- **Larger degrees act for sure** once a smaller degree acts with positive probability. -/
theorem comp_one_of_lt (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ} (hkk : k < k')
    (hpos : 0 < σ k) : σ k' = 1 := by
  obtain ⟨hp0, hp1⟩ := comp_p_mem hw hsum h
  by_contra hne
  have ha := h.act k hpos
  have hi := h.idle k' (lt_of_le_of_ne (h.le_one k') hne)
  simp only [compPayoff] at ha hi
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hle : q ^ k' ≤ q ^ k := pow_le_pow_of_le_one hq0 hq1 hkk.le
  have hq_ne1 : q ≠ 1 := by
    rintro h1
    rw [h1, one_pow] at ha
    linarith
  have hq_ne0 : q ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (by omega)] at hi
    linarith
  have hlt : q ^ k' < q ^ k :=
    pow_lt_pow_right_of_lt_one₀ (lt_of_le_of_ne hq0 (Ne.symm hq_ne0))
      (lt_of_le_of_ne hq1 hq_ne1) hkk
  linarith

/-- **Equilibrium actions are non-decreasing in degree.** -/
theorem comp_monotone (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ}
    (hkk : k ≤ k') : σ k ≤ σ k' := by
  rcases hkk.lt_or_eq with hlt | rfl
  · rcases (h.nonneg k).lt_or_eq with hpos | hz
    · rw [comp_one_of_lt hc0 hc1 hw hsum h hlt hpos]
      exact h.le_one k
    · rw [← hz]
      exact h.nonneg k'
  · exact le_rfl

/-- **At most one degree mixes strictly.** -/
theorem comp_mixed_unique (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ k ∈ D, 0 ≤ w k)
    (hsum : ∑ k ∈ D, w k = 1) (h : IsCompEquilibrium c D w σ p) {k k' : ℕ}
    (hk : 0 < σ k ∧ σ k < 1) (hk' : 0 < σ k' ∧ σ k' < 1) : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hlt
  · exact absurd (comp_one_of_lt hc0 hc1 hw hsum h hlt hk.1) hk'.2.ne
  · exact heq
  · exact absurd (comp_one_of_lt hc0 hc1 hw hsum h hlt hk'.1) hk.2.ne

/-- **Nobody acting is an equilibrium.** -/
theorem zero_isEquilibrium (hc0 : 0 < c) : IsCompEquilibrium c D w (fun _ => 0) 0 := by
  refine ⟨fun _ => le_rfl, fun _ => zero_le_one, by simp, fun k hk => absurd hk (lt_irrefl _),
    fun k _ => ?_⟩
  simp only [compPayoff, sub_zero, one_pow]
  linarith

/-- **Every agent of positive degree acting is an equilibrium.** -/
theorem full_isEquilibrium (hc0 : 0 < c) (hc1 : c < 1) (hD : ∀ k ∈ D, 1 ≤ k)
    (hsum : ∑ k ∈ D, w k = 1) :
    IsCompEquilibrium c D w (fun k => if k = 0 then 0 else 1) 1 := by
  refine ⟨fun k => by split_ifs <;> norm_num, fun k => by split_ifs <;> norm_num, ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · refine hsum.symm.trans (sum_congr rfl fun k hk => ?_)
    have : k ≠ 0 := by have := hD k hk; omega
    simp [this]
  · have : k ≠ 0 := by rintro rfl; simp at hk
    simp only [compPayoff, sub_self, zero_pow this]
    linarith
  · have : k = 0 := by by_contra h0; simp [h0] at hk
    subst this
    simp only [compPayoff, pow_zero]
    linarith

end NetworkGames

end Econ
