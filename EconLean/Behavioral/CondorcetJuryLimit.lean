/-
# The Condorcet jury theorem: large juries are almost surely right

References. M. de Condorcet (1785), *Essai*; D. Austen-Smith and J. S. Banks (1996),
"Information Aggregation, Rationality, and the Condorcet Jury Theorem", *APSR* 90(1)
(cited descriptively; result numbers not checked).

**Setting.** As in `Behavioral/CondorcetJury.lean`: `maj m p` is the probability that the
majority of `2m + 1` independent jurors, each correct with probability `p`, is correct.

**Results.**
* `sum_bin`: the binomial probabilities sum to `1` (binomial theorem).
* `one_sub_maj`: the majority errs with probability `∑_{k ≤ m} bin (2m+1) p k`.
* `bin_nonneg`, `maj_le_one`: for `0 ≤ p ≤ 1`, `bin n p k ≥ 0` and `maj m p ≤ 1`.
* `one_sub_maj_le` (an explicit error bound): for `1/2 ≤ p ≤ 1`,
  `1 - maj m p ≤ (1 - p) (4 p (1 - p))^m`, so the error vanishes geometrically at rate
  `4p(1 - p) < 1` when `p > 1/2` (the proof uses Mathlib's
  `Nat.sum_range_choose_halfway`: `∑_{k ≤ m} C(2m+1, k) = 4^m`).
* `maj_tendsto_one` (Condorcet): for `1/2 < p ≤ 1`, `maj m p → 1` as the jury grows.

Scope: odd juries of independent, equally competent, sincere jurors.
-/
module

public import EconLean.Behavioral.CondorcetJury
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Econ

namespace CondorcetJury

open Finset Filter Topology

theorem sum_bin (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), bin n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun k _ => by unfold bin; ring

/-- **The majority errs** with the probability of at most `m` correct jurors. -/
theorem one_sub_maj (m : ℕ) (p : ℝ) :
    1 - maj m p = ∑ k ∈ range (m + 1), bin (2 * m + 1) p k := by
  rw [← sum_bin (2 * m + 1) p]
  unfold maj tail
  rw [← sum_sub_distrib]
  have : ∀ k, bin (2 * m + 1) p k - (if m + 1 ≤ k then bin (2 * m + 1) p k else 0) =
      if k < m + 1 then bin (2 * m + 1) p k else 0 := by
    intro k
    by_cases h : m + 1 ≤ k
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]
  simp_rw [this]
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

theorem bin_nonneg (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : 0 ≤ bin n p k := by
  unfold bin
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem maj_le_one (m : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : maj m p ≤ 1 := by
  have h := one_sub_maj m p
  have : 0 ≤ ∑ k ∈ range (m + 1), bin (2 * m + 1) p k :=
    sum_nonneg fun k _ => bin_nonneg _ h0 h1 k
  linarith

/-- **Error bound.** -/
theorem one_sub_maj_le (m : ℕ) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    1 - maj m p ≤ (1 - p) * (4 * p * (1 - p)) ^ m := by
  rw [one_sub_maj]
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  have hterm : ∀ k ∈ range (m + 1), bin (2 * m + 1) p k ≤
      ((2 * m + 1).choose k : ℝ) * (p ^ m * (1 - p) ^ (m + 1)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    unfold bin
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have e : 2 * (k + d) + 1 - k = (k + d + 1) + d := by omega
    rw [e, pow_add (1 - p) (k + d + 1) d, pow_add p k d]
    have h1' : (1 - p) ^ d ≤ p ^ d := pow_le_pow_left₀ hq0 hqp d
    have : 0 ≤ p ^ k * (1 - p) ^ (k + d + 1) := by
      have : 0 ≤ p := by linarith
      positivity
    calc p ^ k * ((1 - p) ^ (k + d + 1) * (1 - p) ^ d)
        = (p ^ k * (1 - p) ^ (k + d + 1)) * (1 - p) ^ d := by ring
      _ ≤ (p ^ k * (1 - p) ^ (k + d + 1)) * p ^ d := mul_le_mul_of_nonneg_left h1' this
      _ = p ^ k * p ^ d * (1 - p) ^ (k + d + 1) := by ring
  calc ∑ k ∈ range (m + 1), bin (2 * m + 1) p k
      ≤ ∑ k ∈ range (m + 1), ((2 * m + 1).choose k : ℝ) * (p ^ m * (1 - p) ^ (m + 1)) :=
        sum_le_sum hterm
    _ = (4 : ℝ) ^ m * (p ^ m * (1 - p) ^ (m + 1)) := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose_halfway m
    _ = (1 - p) * (4 * p * (1 - p)) ^ m := by
        rw [mul_pow, mul_pow, pow_succ]
        ring

/-- **The Condorcet jury theorem** (limit): with competent jurors, the probability of a
correct majority tends to `1` as the jury grows. -/
theorem maj_tendsto_one {p : ℝ} (h0 : 1 / 2 < p) (h1 : p ≤ 1) :
    Tendsto (fun m => maj m p) atTop (𝓝 1) := by
  have hr0 : 0 ≤ 4 * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hr1 : 4 * p * (1 - p) < 1 := by nlinarith
  have hlim : Tendsto (fun m : ℕ => 1 - (1 - p) * (4 * p * (1 - p)) ^ m) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (1 - p)
    simpa using this.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun m => ?_) (fun m => maj_le_one m (by linarith) h1)
  have := one_sub_maj_le m h0.le h1
  simp only
  linarith

end CondorcetJury

end Econ
