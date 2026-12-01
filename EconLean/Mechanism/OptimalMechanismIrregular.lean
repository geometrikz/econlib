/-
# Optimal selling to one buyer without regularity (discrete types)

Riley and Zeckhauser (1983), *Optimal selling strategies*, QJE; cf. Myerson (1981), §6
(ironing); Börgers, *An Introduction to the Theory of Mechanism Design*, ch. 2.
Setting of `Mechanism/OptimalMechanism.lean`: one buyer with type `j < n` of
probability `f j ≥ 0` and value `θ j`, now **strictly** increasing.

`postedPrice_isOptimal_of_regular` needs regular virtual values. Here no regularity is assumed:

* `monotone_of_isIC`: with strictly increasing values, IC forces the sale probability to be
  nondecreasing.
* `sum_mul_eq_sum_layers`: a nondecreasing `q` is a nonnegative combination of posted-price
  allocations `postedQ m` (the layers `q m − q (m − 1)`), so `∑ q w` is the same combination of
  posted-price revenues `R m = ∑_{j ≥ m} w j`.
* `exists_optimal_postedPrice` (**a posted price is optimal**, Riley–Zeckhauser): for every
  finite-support distribution, some posted price `θ m` (`m ≤ n`; `m = n` is not selling) is IC,
  IR and earns at least as much as every IC and IR mechanism with sale probabilities in
  `[0, 1]`.
* `irr_not_regular_not_singleCrossing`, `irr_postedPrice_optimal`, `irr_naive_cutoff_worse`:
  values `1, 2, 3` with probabilities `53/100, 1/50, 9/20` have virtual weights `+, −, +`, so
  no single-crossing cutoff exists (`postedPrice_isOptimal` and
  `postedPrice_isOptimal_of_regular` do not apply). The optimal price is `3`, while selling to
  every type with a nonnegative virtual weight (price `1`) earns strictly less.

Not formalized: ironing with many bidders (where the ironed virtual value matters for the
allocation); ties in values (the result still holds by merging tied types, but `monotone_of_isIC`
needs strictly increasing values).
-/
module

public import EconLean.Mechanism.OptimalMechanism
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Econ

open Finset

variable {n : ℕ} {θ f : ℕ → ℝ}

/-- With strictly increasing values, **IC implies a nondecreasing sale probability**. -/
theorem monotone_of_isIC (hθ : StrictMonoOn θ (Set.Iio n)) {q p : ℕ → ℝ}
    (hIC : IsICDiscrete n θ q p) : MonotoneOn q (Set.Iio n) := by
  intro j hj k hk hjk
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  have h1 := hIC j hj k hk
  have h2 := hIC k hk j hj
  have hd : 0 < θ k - θ j := sub_pos.2 (hθ hj hk hlt)
  by_contra hq
  push Not at hq
  nlinarith

/-- The layer of `q` at `m`: `q m − q (m − 1)`, with `q (−1) = 0`. -/
def allocLayer (q : ℕ → ℝ) (m : ℕ) : ℝ := q m - if m = 0 then 0 else q (m - 1)

theorem sum_allocLayer (q : ℕ → ℝ) (n : ℕ) : ∑ m ∈ range (n + 1), allocLayer q m = q n := by
  induction n with
  | zero => simp [allocLayer]
  | succ n ih => rw [sum_range_succ, ih, allocLayer]; simp

/-- **Layer decomposition** (summation by parts): `∑_{j<n} q j g j = ∑_{m<n} allocLayer q m ·
∑_{m ≤ j < n} g j`. -/
theorem sum_mul_eq_sum_layers (q g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, q j * g j = ∑ m ∈ range n, allocLayer q m * ∑ j ∈ Ico m n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have e : ∀ m ∈ range n, allocLayer q m * ∑ j ∈ Ico m (n + 1), g j =
        allocLayer q m * ∑ j ∈ Ico m n, g j + allocLayer q m * g n := fun m hm => by
      rw [sum_Ico_succ_top (by have := mem_range.1 hm; omega), mul_add]
    rw [sum_congr rfl e, sum_add_distrib, ← sum_mul]
    have hs : ∑ m ∈ range n, allocLayer q m = q n - allocLayer q n := by
      have := sum_allocLayer q n
      rw [sum_range_succ] at this
      linarith
    rw [hs, Nat.Ico_succ_singleton, sum_singleton]
    ring

/-- The posted-price revenue at cutoff `m` is the tail sum of virtual weights. -/
theorem postedPrice_revenue_eq_tail (m : ℕ) :
    ∑ k ∈ range n, f k * postedP θ m k = ∑ j ∈ Ico m n, virtualWeight n θ f j := by
  rw [postedPrice_revenue]
  simp only [postedQ, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- A nondecreasing allocation in `[0, 1]` has virtual surplus at most the best posted-price
revenue (`m ≤ n`; `m = n` gives `0`). -/
theorem virtualSurplus_le_best_postedPrice {q : ℕ → ℝ} (hq : ∀ j < n, 0 ≤ q j ∧ q j ≤ 1)
    (hmono : MonotoneOn q (Set.Iio n)) {m : ℕ}
    (hbest : ∀ m' ≤ n, ∑ j ∈ Ico m' n, virtualWeight n θ f j ≤
      ∑ j ∈ Ico m n, virtualWeight n θ f j) :
    ∑ j ∈ range n, q j * virtualWeight n θ f j ≤ ∑ j ∈ Ico m n, virtualWeight n θ f j := by
  set R := ∑ j ∈ Ico m n, virtualWeight n θ f j
  have hR0 : 0 ≤ R := by simpa using hbest n le_rfl
  rw [sum_mul_eq_sum_layers]
  have hlayer : ∀ k ∈ range n, 0 ≤ allocLayer q k := fun k hk => by
    have hk' := mem_range.1 hk
    unfold allocLayer
    split_ifs with h
    · simpa using (hq k hk').1
    · exact sub_nonneg.2 (hmono (show k - 1 < n by omega) hk' (by omega))
  calc ∑ k ∈ range n, allocLayer q k * ∑ j ∈ Ico k n, virtualWeight n θ f j
      ≤ ∑ k ∈ range n, allocLayer q k * R :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hbest k (mem_range.1 hk).le) (hlayer k hk)
    _ = (∑ k ∈ range n, allocLayer q k) * R := by rw [sum_mul]
    _ ≤ R := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hR0]
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [sum_allocLayer]
          exact mul_le_of_le_one_left hR0 (hq n' (by omega)).2

/-- **The best posted price is optimal** without regularity: if the cutoff `m ≤ n` maximizes
the posted-price revenue `∑_{m ≤ j < n} w j`, the posted price `θ m` is IC, IR and earns at least
as much as every IC and IR mechanism with sale probabilities in `[0, 1]`. -/
theorem postedPrice_isOptimal_of_best (hθ : StrictMonoOn θ (Set.Iio n))
    (hf : ∀ k < n, 0 ≤ f k) {m : ℕ}
    (hbest : ∀ m' ≤ n, ∑ j ∈ Ico m' n, virtualWeight n θ f j ≤
      ∑ j ∈ Ico m n, virtualWeight n θ f j) :
    IsICDiscrete n θ (postedQ m) (postedP θ m) ∧ IsIRDiscrete n θ (postedQ m) (postedP θ m) ∧
      ∀ q p : ℕ → ℝ, (∀ j < n, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete n θ q p →
        IsIRDiscrete n θ q p →
        ∑ k ∈ range n, f k * p k ≤ ∑ k ∈ range n, f k * postedP θ m k := by
  refine ⟨(postedPrice_IC_IR hθ.monotoneOn m).1, (postedPrice_IC_IR hθ.monotoneOn m).2,
    fun q p hq hIC hIR => ?_⟩
  rw [postedPrice_revenue_eq_tail]
  exact (revenue_le_virtual hf hIC hIR).trans
    (virtualSurplus_le_best_postedPrice hq (monotone_of_isIC hθ hIC) hbest)

/-- **A posted price is optimal for every finite-support distribution** (Riley–Zeckhauser
1983): with strictly increasing values and no regularity assumption, some posted price `θ m`
(`m ≤ n`; `m = n` means not selling) is IC, IR and earns at least as much as every IC and IR
mechanism with sale probabilities in `[0, 1]`. -/
theorem exists_optimal_postedPrice (hθ : StrictMonoOn θ (Set.Iio n)) (hf : ∀ k < n, 0 ≤ f k) :
    ∃ m ≤ n, IsICDiscrete n θ (postedQ m) (postedP θ m) ∧
      IsIRDiscrete n θ (postedQ m) (postedP θ m) ∧
      ∀ q p : ℕ → ℝ, (∀ j < n, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete n θ q p →
        IsIRDiscrete n θ q p →
        ∑ k ∈ range n, f k * p k ≤ ∑ k ∈ range n, f k * postedP θ m k := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (n + 1))
    (fun m => ∑ j ∈ Ico m n, virtualWeight n θ f j) nonempty_range_add_one
  exact ⟨m, Nat.lt_succ_iff.1 (mem_range.1 hm), postedPrice_isOptimal_of_best hθ hf
    fun m' hm' => hmax m' (mem_range.2 (Nat.lt_succ_iff.2 hm'))⟩

/-! ### Witness: an irregular distribution -/

/-- Probabilities `53/100, 1/50, 9/20` on the values `1, 2, 3`. -/
noncomputable def irrF (j : ℕ) : ℝ :=
  if j = 0 then 53 / 100 else if j = 1 then 1 / 50 else 9 / 20

/-- Values `1, 2, 3`. -/
def irrθ (j : ℕ) : ℝ := (j : ℝ) + 1

theorem irr_virtualWeight :
    virtualWeight 3 irrθ irrF 0 = 3 / 50 ∧ virtualWeight 3 irrθ irrF 1 = -41 / 100 ∧
      virtualWeight 3 irrθ irrF 2 = 27 / 20 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [virtualWeight, upperMass, irrθ, irrF, sum_Ico_eq_sum_range, sum_range_succ]

/-- **Irregular, and no single-crossing cutoff**: the virtual weights are `+, −, +`, so neither
`postedPrice_isOptimal` (single crossing) nor `postedPrice_isOptimal_of_regular` applies. -/
theorem irr_not_regular_not_singleCrossing :
    ¬ IsRegularDiscrete 3 irrθ irrF ∧
      ¬ ∃ m, (∀ j < 3, j < m → virtualWeight 3 irrθ irrF j ≤ 0) ∧
        (∀ j < 3, m ≤ j → 0 ≤ virtualWeight 3 irrθ irrF j) := by
  obtain ⟨h0, h1, h2⟩ := irr_virtualWeight
  refine ⟨fun hreg => ?_, fun ⟨m, hlow, hhigh⟩ => ?_⟩
  · have := hreg (show (0 : ℕ) ∈ Set.Iio 3 by simp) (show (1 : ℕ) ∈ Set.Iio 3 by simp)
      zero_le_one
    simp only [h0, h1] at this
    norm_num [irrF] at this
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := hhigh 1 (by norm_num) (by norm_num)
      linarith
    · have := hlow 0 (by norm_num) hm
      linarith

/-- Yet **the posted price `3` (cutoff `2`) is optimal** here: the posted-price revenues are
`1, 47/50, 27/20, 0` for cutoffs `0, 1, 2, 3`. -/
theorem irr_postedPrice_optimal :
    IsICDiscrete 3 irrθ (postedQ 2) (postedP irrθ 2) ∧
      IsIRDiscrete 3 irrθ (postedQ 2) (postedP irrθ 2) ∧
      ∀ q p : ℕ → ℝ, (∀ j < 3, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete 3 irrθ q p →
        IsIRDiscrete 3 irrθ q p →
        ∑ k ∈ range 3, irrF k * p k ≤ ∑ k ∈ range 3, irrF k * postedP irrθ 2 k := by
  obtain ⟨h0, h1, h2⟩ := irr_virtualWeight
  refine postedPrice_isOptimal_of_best (fun a _ b _ hab => by
    simp only [irrθ]; exact_mod_cast Nat.add_lt_add_right hab 1)
    (fun k _ => by unfold irrF; split_ifs <;> norm_num) fun m' hm' => ?_
  interval_cases m' <;>
    simp [sum_Ico_eq_sum_range, sum_range_succ, h0, h1, h2] <;> norm_num

/-- **The naive cutoff is wrong**: selling to every type with nonnegative virtual weight (here
all types, price `1`, revenue `1`) earns strictly less than the optimal price `3` (revenue
`27/20`). -/
theorem irr_naive_cutoff_worse :
    0 ≤ virtualWeight 3 irrθ irrF 0 ∧
      ∑ k ∈ range 3, irrF k * postedP irrθ 0 k = 1 ∧
      ∑ k ∈ range 3, irrF k * postedP irrθ 2 k = 27 / 20 := by
  obtain ⟨h0, -, -⟩ := irr_virtualWeight
  refine ⟨by rw [h0]; norm_num, ?_, ?_⟩ <;>
    norm_num [sum_range_succ, postedP, irrF, irrθ]

end Econ
