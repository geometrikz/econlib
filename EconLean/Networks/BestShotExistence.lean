/-
# Existence of a symmetric equilibrium in the best-shot network game

References. A. Galeotti, S. Goyal, M. O. Jackson, F. Vega-Redondo and L. Yariv
(2010), "Network Games", *Review of Economic Studies* 77(1) (existence of
symmetric equilibria in degree-based games of incomplete information) (cited
descriptively; result numbers not checked against the text).

**Setting.** As in `BestShotDegree.lean`: an agent of degree `k` gets `1 - c` by
acting and `1 - (1 - p) ^ k` by not acting, where `p` is the probability that a
random neighbour acts, `p = ∑_{k ∈ D} w k σ k` for a neighbour-degree
distribution `w ≥ 0` on a finite `D` with `∑ w = 1` (in GGJVY, `w k ∝ k P(k)`
for the degree distribution `P`; neighbours' degrees are independent).

**Result.** `exists_equilibrium`: a symmetric equilibrium exists, for every
cost `c` (no further assumptions on `c` or `D`).

**Proof idea.** Let `H⁺ p` (resp. `H⁻ p`) be the probability that a random
neighbour weakly (resp. strictly) prefers to act when others act with
probability `p`. Take `p* = sup {p ∈ [0, 1] | p ≤ H⁺ p}`. Since `p ↦ (1 - p) ^ k`
is continuous, near `p*` no degree that strictly prefers one action changes its
preference; this gives `H⁻ p* ≤ p* ≤ H⁺ p*`. Degrees indifferent at `p*` then
mix with a common probability chosen so that `∑ w σ = p*`.
-/
module

public import EconLean.Networks.BestShotDegree
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Real

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkGames

open Finset Filter Topology
open scoped Classical

/-- Probability that a random neighbour weakly prefers to act. -/
def hUp (c : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ D, w k * if c ≤ (1 - p) ^ k then 1 else 0

/-- Probability that a random neighbour strictly prefers to act. -/
def hLo (c : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ D, w k * if c < (1 - p) ^ k then 1 else 0

variable {c : ℝ} {D : Finset ℕ} {w : ℕ → ℝ}

lemma hUp_nonneg (hw : ∀ k ∈ D, 0 ≤ w k) (p : ℝ) : 0 ≤ hUp c D w p :=
  sum_nonneg fun k hk => mul_nonneg (hw k hk) (by split_ifs <;> norm_num)

lemma hLo_le_one (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) (p : ℝ) :
    hLo c D w p ≤ 1 := by
  rw [← hsum]
  exact sum_le_sum fun k hk =>
    mul_le_of_le_one_right (hw k hk) (by split_ifs <;> norm_num)

lemma continuous_q (k : ℕ) : Continuous fun p : ℝ => (1 - p) ^ k := by fun_prop

/-- Near `p₀`, `hUp` does not exceed its value at `p₀`. -/
lemma hUp_eventually_le (hw : ∀ k ∈ D, 0 ≤ w k) (p₀ : ℝ) :
    ∀ᶠ p in 𝓝 p₀, hUp c D w p ≤ hUp c D w p₀ := by
  have : ∀ᶠ p in 𝓝 p₀, ∀ k ∈ D, (1 - p₀) ^ k < c → (1 - p) ^ k < c := by
    rw [eventually_all_finset]
    intro k _
    by_cases h : (1 - p₀) ^ k < c
    · filter_upwards [(continuous_q k).continuousAt.eventually_lt continuousAt_const h]
        with p hp _ using hp
    · exact Eventually.of_forall fun p h' => absurd h' h
  filter_upwards [this] with p hp
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw k hk)
  by_cases h : (1 - p₀) ^ k < c
  · simp [not_le.2 (hp k hk h), not_le.2 h]
  · simp [not_lt.1 h]
    split_ifs <;> norm_num

/-- Near `p₀`, `hUp` is at least the value of `hLo` at `p₀`. -/
lemma hLo_le_hUp_eventually (hw : ∀ k ∈ D, 0 ≤ w k) (p₀ : ℝ) :
    ∀ᶠ p in 𝓝 p₀, hLo c D w p₀ ≤ hUp c D w p := by
  have : ∀ᶠ p in 𝓝 p₀, ∀ k ∈ D, c < (1 - p₀) ^ k → c < (1 - p) ^ k := by
    rw [eventually_all_finset]
    intro k _
    by_cases h : c < (1 - p₀) ^ k
    · filter_upwards [continuousAt_const.eventually_lt (continuous_q k).continuousAt h]
        with p hp _ using hp
    · exact Eventually.of_forall fun p h' => absurd h' h
  filter_upwards [this] with p hp
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw k hk)
  by_cases h : c < (1 - p₀) ^ k
  · simp [h, (hp k hk h).le]
  · simp [h]
    split_ifs <;> norm_num

/-- **Existence of a symmetric equilibrium** of the best-shot network game. -/
theorem exists_equilibrium (hw : ∀ k ∈ D, 0 ≤ w k) (hsum : ∑ k ∈ D, w k = 1) :
    ∃ σ p, IsEquilibrium c D w σ p := by
  set S : Set ℝ := {p | 0 ≤ p ∧ p ≤ 1 ∧ p ≤ hUp c D w p} with hS
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one, hUp_nonneg hw 0⟩
  have hbdd : BddAbove S := ⟨1, fun p hp => hp.2.1⟩
  set ps := sSup S with hps
  have hp0 : 0 ≤ ps := le_csSup hbdd h0
  have hp1 : ps ≤ 1 := csSup_le ⟨0, h0⟩ fun p hp => hp.2.1
  -- `ps ≤ hUp ps`
  have hA : ps ≤ hUp c D w ps := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hUp_eventually_le (c := c) hw ps)
    have hm : max (ps - ε) (hUp c D w ps) < ps := max_lt (by linarith) hlt
    obtain ⟨p, hpS, hmp⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hm
    have hple : p ≤ ps := le_csSup hbdd hpS
    have hd : dist p ps < ε := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [le_max_left (ps - ε) (hUp c D w ps)]
    have := hεP hd
    linarith [hpS.2.2, le_max_right (ps - ε) (hUp c D w ps)]
  -- `hLo ps ≤ ps`
  have hB : hLo c D w ps ≤ ps := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hLo_le_hUp_eventually (c := c) hw ps)
    set q := min (ps + ε / 2) (hLo c D w ps) with hq
    have hq1 : ps < q := lt_min (by linarith) hlt
    have hq2 : q ≤ hLo c D w ps := min_le_right _ _
    have hq3 : q ≤ ps + ε / 2 := min_le_left _ _
    have hd : dist q ps < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hqS : q ∈ S := ⟨by linarith, hq2.trans (hLo_le_one hw hsum ps), hq2.trans (hεP hd)⟩
    linarith [le_csSup hbdd hqS]
  -- the indifferent mass
  have hd0 : hLo c D w ps ≤ hUp c D w ps :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (by split_ifs with h1 h2 <;> first | exact absurd h1.le h2 | norm_num) (hw k hk)
  set d := hUp c D w ps - hLo c D w ps with hd
  set s : ℝ := if d = 0 then 0 else (ps - hLo c D w ps) / d with hs
  have hs0 : 0 ≤ s := by
    rw [hs]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := by
    rw [hs]; split_ifs with h
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h))).2 (by linarith)
  have hsd : hLo c D w ps + s * d = ps := by
    rw [hs]; split_ifs with h
    · linarith
    · field_simp
      ring
  let σ : ℕ → ℝ := fun k =>
    if c < (1 - ps) ^ k then 1 else if c ≤ (1 - ps) ^ k then s else 0
  refine ⟨σ, ps, ⟨fun k => ?_, fun k => ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  · simp only [σ]; split_ifs <;> linarith
  · simp only [σ]; split_ifs <;> linarith
  · have hterm : ∀ k, w k * σ k = w k * (if c < (1 - ps) ^ k then 1 else 0) +
        s * (w k * (if c ≤ (1 - ps) ^ k then 1 else 0) -
          w k * (if c < (1 - ps) ^ k then 1 else 0)) := by
      intro k
      simp only [σ]
      split_ifs with h1 h2 <;> first | exact absurd h1.le h2 | ring
    rw [sum_congr rfl fun k _ => hterm k, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    exact hsd.symm
  · simp only [actPayoff, idlePayoff]
    simp only [σ] at hk
    split_ifs at hk with h1 h2
    · linarith
    · linarith
    · exact absurd hk (lt_irrefl _)
  · simp only [actPayoff, idlePayoff]
    simp only [σ] at hk
    split_ifs at hk with h1 h2
    · exact absurd hk (lt_irrefl _)
    · linarith
    · linarith

end NetworkGames

end Econ
