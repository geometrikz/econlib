/-
# The Condorcet jury theorem: majorities are wiser than their members

References. M. de Condorcet (1785), *Essai sur l'application de l'analyse à la
probabilité des décisions rendues à la pluralité des voix*; D. Austen-Smith and
J. S. Banks (1996), "Information Aggregation, Rationality, and the Condorcet Jury
Theorem", *APSR* 90(1) (cited descriptively; result numbers not checked).

**Setting.** `2m + 1` jurors vote independently; each is correct with probability `p`
(and wrong with probability `1 - p`). `bin n p k = C(n, k) p^k (1 - p)^(n - k)` is the
probability that exactly `k` of `n` jurors are correct, `tail n p j` the probability that
at least `j` are, and `maj m p = tail (2m + 1) p (m + 1)` the probability that the simple
majority is correct. Sincere voting is assumed (the strategic-voting issues raised by
Austen-Smith–Banks are not modelled).

**Results.**
* `tail_succ`: adding a juror, `tail (n+1) p (j+1) = tail n p (j+1) + p · bin n p j`
  (stated for `j ≤ n`); `tail_pred`: `tail n p j = tail n p (j+1) + bin n p j` (`j ≤ n`).
  Helpers: `bin_eq_zero`, `bin_succ` (Pascal), `sum_shift`.
* `maj_succ` (the two-new-jurors identity): `maj (m+1) p - maj m p =
  C(2m+1, m+1) (p(1-p))^(m+1) (2p - 1)`: two more jurors change the verdict only when the
  old majority was decided by one vote.
* `maj_zero`: a single juror is right with probability `p`.
* `maj_strictMono` (Condorcet): if `1/2 < p < 1`, the probability of a correct majority
  strictly increases with the jury size; `maj_gt` hence a jury of 3 or more beats a single
  juror. `maj_half`: at `p = 1/2` it is always `1/2`; `maj_strictAnti`: for
  `0 < p < 1/2` it strictly decreases.
Independence and identical competence enter through the binomial formula (the results
are identities about binomial tails); only odd juries are compared, and the limit
`maj m p → 1` is not formalized here.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Econ

namespace CondorcetJury

open Finset

/-- Probability that exactly `k` of `n` jurors are correct. -/
def bin (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Probability that at least `j` of `n` jurors are correct. -/
def tail (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := ∑ k ∈ range (n + 1), if j ≤ k then bin n p k else 0

/-- Probability that the majority of `2m + 1` jurors is correct. -/
def maj (m : ℕ) (p : ℝ) : ℝ := tail (2 * m + 1) p (m + 1)

theorem bin_eq_zero {n k : ℕ} (h : n < k) (p : ℝ) : bin n p k = 0 := by
  simp [bin, Nat.choose_eq_zero_of_lt h]

/-- Pascal's rule for binomial probabilities. -/
theorem bin_succ (n : ℕ) (p : ℝ) (k : ℕ) :
    bin (n + 1) p (k + 1) = p * bin n p k + (1 - p) * bin n p (k + 1) := by
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    unfold bin
    rw [Nat.choose_succ_succ', Nat.cast_add]
    have e1 : k + d + 1 + 1 - (k + 1) = d + 1 := by omega
    have e2 : k + d + 1 - k = d + 1 := by omega
    have e3 : k + d + 1 - (k + 1) = d := by omega
    rw [e1, e2, e3]
    ring
  · rw [bin_eq_zero (Nat.lt_succ_self k)]
    simp [bin]
    ring
  · rw [bin_eq_zero (by omega), bin_eq_zero h, bin_eq_zero (by omega)]
    ring

theorem sum_shift (n : ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfn : f (n + 1) = 0) :
    ∑ k ∈ range (n + 1), f (k + 1) = ∑ k ∈ range (n + 1), f k := by
  have h1 := sum_range_succ' f (n + 1)
  have h2 := sum_range_succ f (n + 1)
  rw [hf0, add_zero] at h1
  rw [hfn, add_zero] at h2
  rw [← h1, h2]

/-- **Adding a juror.** -/
theorem tail_succ (n : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ n) :
    tail (n + 1) p (j + 1) = tail n p (j + 1) + p * bin n p j := by
  unfold tail
  rw [sum_range_succ']
  simp only [Nat.add_le_add_iff_right, Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte,
    add_zero, bin_succ]
  have hsplit : ∀ k, (if j ≤ k then p * bin n p k + (1 - p) * bin n p (k + 1) else 0) =
      p * ((if j + 1 ≤ k then bin n p k else 0) + if k = j then bin n p k else 0) +
        (1 - p) * (if j + 1 ≤ k + 1 then bin n p (k + 1) else 0) := by
    intro k
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : j ≤ k
      · have : j + 1 ≤ k := by omega
        simp [h1, h2, this]
      · have : ¬ j + 1 ≤ k := by omega
        simp [h1, h2, this]
  simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_range]
  have hj' : j < n + 1 := by omega
  simp only [hj', ↓reduceIte]
  rw [sum_shift n (fun k => if j + 1 ≤ k then bin n p k else 0) (by simp)
    (by simp [bin_eq_zero (Nat.lt_succ_self n)])]
  ring

theorem tail_pred (n : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ n) :
    tail n p j = tail n p (j + 1) + bin n p j := by
  unfold tail
  have : ∀ k, (if j ≤ k then bin n p k else 0) =
      (if j + 1 ≤ k then bin n p k else 0) + if k = j then bin n p k else 0 := by
    intro k
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : j ≤ k
      · have : j + 1 ≤ k := by omega
        simp [h1, h2, this]
      · have : ¬ j + 1 ≤ k := by omega
        simp [h1, h2, this]
  simp_rw [this, sum_add_distrib, sum_ite_eq', mem_range]
  simp [show j < n + 1 by omega]

/-- **Two more jurors.** -/
theorem maj_succ (m : ℕ) (p : ℝ) :
    maj (m + 1) p - maj m p =
      ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
  unfold maj
  have e : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
  rw [e, show m + 1 + 1 = (m + 1) + 1 from rfl, tail_succ (2 * m + 2) p (by omega),
    tail_succ (2 * m + 1) p (by omega), tail_pred (2 * m + 1) p (j := m + 1) (by omega)]
  unfold bin
  have c : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1) := by
    have h1 := Nat.choose_succ_succ' (2 * m + 1) m
    have h2 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1; omega
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, h1, h2]; ring
  rw [c, show 2 * m + 2 - (m + 1) = m + 1 by omega, show 2 * m + 1 - (m + 1) = m by omega]
  push_cast
  rw [mul_pow]
  ring

theorem maj_zero (p : ℝ) : maj 0 p = p := by
  simp [maj, tail, bin, sum_range_succ]

/-- **The Condorcet jury theorem** (monotonicity): with competent jurors (`1/2 < p < 1`),
larger juries are strictly more likely to reach the correct verdict. -/
theorem maj_strictMono {p : ℝ} (h1 : 1 / 2 < p) (h2 : p < 1) : StrictMono (maj · p) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have := maj_succ m p
  have hpos : 0 < ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
    have : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
    have hc : 0 < ((2 * m + 1).choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have : 0 < 2 * p - 1 := by linarith
    positivity
  show maj m p < maj (m + 1) p
  linarith

/-- A jury of `2m + 1 ≥ 3` competent jurors beats a single juror. -/
theorem maj_gt {p : ℝ} (h1 : 1 / 2 < p) (h2 : p < 1) {m : ℕ} (hm : 0 < m) : p < maj m p := by
  have := maj_strictMono h1 h2 hm
  simpa [maj_zero] using this

theorem maj_half (m : ℕ) : maj m (1 / 2) = 1 / 2 := by
  induction m with
  | zero => exact maj_zero _
  | succ m ih =>
    have := maj_succ m (1 / 2)
    norm_num at this
    linarith

/-- With incompetent jurors (`0 < p < 1/2`), larger juries do strictly worse. -/
theorem maj_strictAnti {p : ℝ} (h1 : 0 < p) (h2 : p < 1 / 2) : StrictAnti (maj · p) := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  have := maj_succ m p
  have hneg : ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) < 0 := by
    have : 0 < p * (1 - p) := mul_pos h1 (by linarith)
    have hc : 0 < ((2 * m + 1).choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h3 : 2 * p - 1 < 0 := by linarith
    have : 0 < ((2 * m + 1).choose (m + 1) : ℝ) * (p * (1 - p)) ^ (m + 1) := by positivity
    nlinarith
  show maj (m + 1) p < maj m p
  linarith

end CondorcetJury

end Econ
