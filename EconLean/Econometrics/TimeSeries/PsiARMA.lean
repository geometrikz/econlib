/-
# ψ-weights of a general ARMA(p+1, q) and the causal representation

Hamilton, *Time Series Analysis* (1994), §3.5; Brockwell and Davis (1991), Thm 3.1.1
(existence direction, pathwise for bounded noise).

The ψ-recursion is linear in the MA coefficients `θ` and commutes with lag shifts:

* `psiW_add`, `psiW_mul`, `psiW_zero`, `psiW_finsetSum` : linearity.
* `psiW_shiftBy` : `ψ(Lᵐθ) = Lᵐψ(θ)`, where `(shiftBy m f)ⱼ = f_{j−m}` for `j ≥ m` and `0` before.
* `psiW_finite_ma` : if `θⱼ = 0` for `j > q`, then `ψ = Σ_{m ≤ q} θₘ · Lᵐ ψ^{AR}`, where
  `ψ^{AR} = psiW φ δ₀` are the pure-AR weights.
* `summable_psiW_of_roots` : **under the root condition, the ψ-weights of every ARMA(p+1, q) are
  absolutely summable**.
* `arma_ma_isARMA_of_roots` : hence for every bounded `ε`, `x_t = Σⱼ ψⱼ ε_{t−j}` solves
  `x_t = Σₖ φₖ x_{t−1−k} + Σ_{j ≤ q} θⱼ ε_{t−j}`.
* `arma11_witness` : the ARMA(1, 1) with `a = 1/2` and any `b` satisfies the root condition, so
  its weights are summable by the general theorem.

Conventions: "ARMA(p+1, q)" means AR order at most `p + 1` and MA order at most `q` (trailing
coefficients may vanish); `θ₀` is not normalised, so `ψ₀ = θ₀` (take `θ₀ = 1` for the textbook
model). The MA sum is written as a `tsum` over `ℕ`, which is a finite sum under `θⱼ = 0` for `j > q`.

Scope: existence only, pathwise for bounded `ε` (excludes Gaussian noise); the L² theory,
uniqueness and the converse of Brockwell–Davis Thm 3.1.1 are not stated.
-/
module

public import EconLean.Econometrics.TimeSeries.PsiSummable

@[expose] public section

namespace Econ.TimeSeries.ARMA

open Finset

variable {p : ℕ}

/-- The lag-`m` shift of a sequence: `(Lᵐ f)ⱼ = f_{j−m}` for `j ≥ m`, and `0` for `j < m`. -/
def shiftBy (m : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun j => if m ≤ j then f (j - m) else 0

theorem psiW_add (φ : Fin (p + 1) → ℝ) (θ θ' : ℕ → ℝ) :
    psiW φ (fun j => θ j + θ' j) = fun j => psiW φ θ j + psiW φ θ' j := by
  refine (psiW_unique φ _ fun j => ?_).symm
  rw [psiW_eq φ θ j, psiW_eq φ θ' j]
  have : ∀ k : Fin (p + 1),
      (if (k : ℕ) + 1 ≤ j then φ k * (psiW φ θ (j - ((k : ℕ) + 1)) + psiW φ θ' (j - ((k : ℕ) + 1)))
        else 0)
      = (if (k : ℕ) + 1 ≤ j then φ k * psiW φ θ (j - ((k : ℕ) + 1)) else 0)
        + (if (k : ℕ) + 1 ≤ j then φ k * psiW φ θ' (j - ((k : ℕ) + 1)) else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
  ring

theorem psiW_mul (φ : Fin (p + 1) → ℝ) (c : ℝ) (θ : ℕ → ℝ) :
    psiW φ (fun j => c * θ j) = fun j => c * psiW φ θ j := by
  refine (psiW_unique φ _ fun j => ?_).symm
  rw [psiW_eq φ θ j, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem psiW_zero (φ : Fin (p + 1) → ℝ) : psiW φ (fun _ => 0) = fun _ => 0 := by
  have := psiW_mul φ 0 (fun _ => 0)
  simpa using this

theorem psiW_finsetSum {ι : Type*} (φ : Fin (p + 1) → ℝ) (s : Finset ι) (θ : ι → ℕ → ℝ) :
    psiW φ (fun j => ∑ m ∈ s, θ m j) = fun j => ∑ m ∈ s, psiW φ (θ m) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psiW_zero φ
  | insert m s hm ih =>
    simp only [Finset.sum_insert hm]
    rw [psiW_add, ih]

/-- **Shift equivariance**: `ψ(Lᵐθ) = Lᵐψ(θ)`. -/
theorem psiW_shiftBy (φ : Fin (p + 1) → ℝ) (m : ℕ) (θ : ℕ → ℝ) :
    psiW φ (shiftBy m θ) = shiftBy m (psiW φ θ) := by
  refine (psiW_unique φ _ fun j => ?_).symm
  simp only [shiftBy]
  by_cases hj : m ≤ j
  · simp only [hj, ↓reduceIte]
    rw [psiW_eq φ θ (j - m)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) + 1 ≤ j - m
    · have h1 : (k : ℕ) + 1 ≤ j := by omega
      have h2 : m ≤ j - ((k : ℕ) + 1) := by omega
      have e : j - ((k : ℕ) + 1) - m = j - m - ((k : ℕ) + 1) := by omega
      simp only [hk, h1, h2, e, ↓reduceIte]
    · by_cases h1 : (k : ℕ) + 1 ≤ j
      · have h2 : ¬ m ≤ j - ((k : ℕ) + 1) := by omega
        simp only [hk, h1, h2, ↓reduceIte, mul_zero]
      · simp only [hk, h1, ↓reduceIte]
  · simp only [hj, ↓reduceIte, zero_add]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 : ¬ m ≤ j - ((k : ℕ) + 1) := by omega
    simp only [h2, ↓reduceIte, mul_zero, ite_self]

/-- A finite MA part is a combination of shifted `δ₀`'s. -/
lemma finite_ma_decomp (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) :
    θ = fun j => ∑ m ∈ range (q + 1), θ m * shiftBy m delta0 j := by
  funext j
  by_cases hjq : j ≤ q
  · rw [Finset.sum_eq_single j]
    · simp [shiftBy, delta0]
    · intro m _ hmj
      simp only [shiftBy, delta0]
      split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
    · intro h; simp at h; omega
  · rw [hq j (by omega)]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_range] at hm
    simp only [shiftBy, delta0]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

/-- **ARMA ψ-weights as shifted AR weights**: `ψ = Σ_{m ≤ q} θₘ · Lᵐ ψ^{AR}`. -/
theorem psiW_finite_ma (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ) {q : ℕ}
    (hq : ∀ j, q < j → θ j = 0) :
    psiW φ θ = fun j => ∑ m ∈ range (q + 1), θ m * shiftBy m (psiW φ delta0) j := by
  conv_lhs => rw [finite_ma_decomp θ hq]
  rw [psiW_finsetSum]
  funext j
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [psiW_mul, psiW_shiftBy]

lemma summable_abs_shiftBy {f : ℕ → ℝ} (hf : Summable fun j => |f j|) (m : ℕ) :
    Summable fun j => |shiftBy m f j| := by
  refine (summable_nat_add_iff m).mp ?_
  simpa [shiftBy] using hf

/-- **Root condition ⇒ summable ARMA ψ-weights.** -/
theorem summable_psiW_of_roots {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) :
    Summable fun j => |psiW φ θ j| := by
  rw [psiW_finite_ma φ θ hq]
  have hs : Summable fun j => ∑ m ∈ range (q + 1), |θ m| * |shiftBy m (psiW φ delta0) j| :=
    summable_sum fun m _ =>
      (summable_abs_shiftBy (summable_psiW_ar_of_roots hroots) m).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hs
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun m _ => abs_mul _ _

/-- **Causal ARMA(p+1, q) representation (existence, bounded `ε`).** Under the root condition,
`x_t = Σⱼ ψⱼ ε_{t−j}` solves `x_t = Σₖ φₖ x_{t−1−k} + Σⱼ θⱼ ε_{t−j}`. -/
theorem arma_ma_isARMA_of_roots {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) {ε : ℤ → ℝ} {K : ℝ} (hε : ∀ t, |ε t| ≤ K) :
    IsARMA 0 φ (fun t => ∑' j : ℕ, θ j * ε (t - j))
      (fun t => ∑' j : ℕ, psiW φ θ j * ε (t - j)) :=
  psi_ma_isARMA φ θ (summable_psiW_of_roots hroots θ hq) hε

/-- **Non-vacuity with a nontrivial MA part.** The ARMA(1, 1) `x_t = x_{t−1}/2 + ε_t + b ε_{t−1}`
satisfies the root condition, its ψ-weights are absolutely summable by
`summable_psiW_of_roots`, and `arma_ma_isARMA_of_roots` gives its causal representation for every
bounded `ε`. -/
theorem arma11_witness (b : ℝ) :
    (∀ z : ℂ, lagPoly (p := 0) (fun _ => ((1 / 2 : ℝ) : ℂ)) z = 0 → 1 < ‖z‖) ∧
    (Summable fun j =>
      |psiW (p := 0) (fun _ => (1 / 2 : ℝ)) (fun j => if j = 0 then 1 else if j = 1 then b else 0) j|) ∧
    ∀ {ε : ℤ → ℝ} {K : ℝ}, (∀ t, |ε t| ≤ K) →
      IsARMA 0 (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun t => ∑' j : ℕ, (if j = 0 then 1 else if j = 1 then b else 0) * ε (t - j))
        (fun t => ∑' j : ℕ, psiW (p := 0) (fun _ => (1 / 2 : ℝ))
          (fun j => if j = 0 then 1 else if j = 1 then b else 0) j * ε (t - j)) := by
  have hroots := psi_summable_witness.1
  have hq : ∀ j, 1 < j → (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) = 0 := fun j hj => by
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  exact ⟨hroots, summable_psiW_of_roots hroots _ hq,
    fun hε => arma_ma_isARMA_of_roots hroots _ hq hε⟩

end Econ.TimeSeries.ARMA
