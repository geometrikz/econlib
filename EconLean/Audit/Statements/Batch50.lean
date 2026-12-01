/-
# Frozen statements: a posted price is optimal without regularity

Headline statements of `Mechanism/OptimalMechanismIrregular`, copied after the adversarial
review recorded in `Audit/REVIEW-batch50.md`. Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling. Do not edit a statement here
without a new review.
-/
module

public import EconLean.Mechanism.OptimalMechanismIrregular

@[expose] public section

namespace Econ.Audit

open Econ Finset

variable {n : ℕ} {θ f : ℕ → ℝ}

theorem frozen_b50_monotone_of_isIC (hθ : StrictMonoOn θ (Set.Iio n)) {q p : ℕ → ℝ}
    (hIC : IsICDiscrete n θ q p) : MonotoneOn q (Set.Iio n) :=
  monotone_of_isIC hθ hIC

theorem frozen_b50_sum_mul_eq_sum_layers (q g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, q j * g j = ∑ m ∈ range n, allocLayer q m * ∑ j ∈ Ico m n, g j :=
  sum_mul_eq_sum_layers q g n

theorem frozen_b50_postedPrice_isOptimal_of_best (hθ : StrictMonoOn θ (Set.Iio n))
    (hf : ∀ k < n, 0 ≤ f k) {m : ℕ}
    (hbest : ∀ m' ≤ n, ∑ j ∈ Ico m' n, virtualWeight n θ f j ≤
      ∑ j ∈ Ico m n, virtualWeight n θ f j) :
    IsICDiscrete n θ (postedQ m) (postedP θ m) ∧ IsIRDiscrete n θ (postedQ m) (postedP θ m) ∧
      ∀ q p : ℕ → ℝ, (∀ j < n, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete n θ q p →
        IsIRDiscrete n θ q p →
        ∑ k ∈ range n, f k * p k ≤ ∑ k ∈ range n, f k * postedP θ m k :=
  postedPrice_isOptimal_of_best hθ hf hbest

theorem frozen_b50_exists_optimal_postedPrice (hθ : StrictMonoOn θ (Set.Iio n))
    (hf : ∀ k < n, 0 ≤ f k) :
    ∃ m ≤ n, IsICDiscrete n θ (postedQ m) (postedP θ m) ∧
      IsIRDiscrete n θ (postedQ m) (postedP θ m) ∧
      ∀ q p : ℕ → ℝ, (∀ j < n, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete n θ q p →
        IsIRDiscrete n θ q p →
        ∑ k ∈ range n, f k * p k ≤ ∑ k ∈ range n, f k * postedP θ m k :=
  exists_optimal_postedPrice hθ hf

theorem frozen_b50_irr_not_regular_not_singleCrossing :
    ¬ IsRegularDiscrete 3 irrθ irrF ∧
      ¬ ∃ m, (∀ j < 3, j < m → virtualWeight 3 irrθ irrF j ≤ 0) ∧
        (∀ j < 3, m ≤ j → 0 ≤ virtualWeight 3 irrθ irrF j) :=
  irr_not_regular_not_singleCrossing

theorem frozen_b50_irr_postedPrice_optimal :
    IsICDiscrete 3 irrθ (postedQ 2) (postedP irrθ 2) ∧
      IsIRDiscrete 3 irrθ (postedQ 2) (postedP irrθ 2) ∧
      ∀ q p : ℕ → ℝ, (∀ j < 3, 0 ≤ q j ∧ q j ≤ 1) → IsICDiscrete 3 irrθ q p →
        IsIRDiscrete 3 irrθ q p →
        ∑ k ∈ range 3, irrF k * p k ≤ ∑ k ∈ range 3, irrF k * postedP irrθ 2 k :=
  irr_postedPrice_optimal

theorem frozen_b50_irr_naive_cutoff_worse :
    0 ≤ virtualWeight 3 irrθ irrF 0 ∧
      ∑ k ∈ range 3, irrF k * postedP irrθ 0 k = 1 ∧
      ∑ k ∈ range 3, irrF k * postedP irrθ 2 k = 27 / 20 :=
  irr_naive_cutoff_worse

end Econ.Audit
