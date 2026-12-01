/-
# Spectral inversion for a finite moving average

Hamilton, *Time Series Analysis* (1994), §6.1 (`γⱼ = ∫_{−π}^{π} s(ω) e^{iωj} dω`); Brockwell and
Davis (1991), §4.3.

* `integral_cos_mul_cos` : `∫_{−π}^{π} cos(hω) cos(kω) dω = π ([h = k] + [h = −k])` for `h, k ∈ ℤ`.
* `maSpec_inversion` : **`∫_{−π}^{π} s(ω) cos(kω) dω = γ(k)` for every `k ∈ ℤ`**, where `s` is the
  MA(q) spectrum (`maSpec`) and `γ = maAutocov` (with `θⱼ = 0` for `j > q`): the spectrum
  determines every autocovariance. (Only this cosine form is proved; the complex form
  `∫ s(ω) e^{iωk} dω = γ(k)` would also need `∫ s(ω) sin(kω) dω = 0`, which is not stated.)
* `ma1_inversion_witness` : for the MA(1), `∫ s(ω) cos ω dω = b` and `∫ s(ω) cos 2ω dω = 0`.
-/
module

public import EconLean.Econometrics.TimeSeries.MASpectrum

@[expose] public section

namespace Econ.TimeSeries.MA

open Finset Real

/-- **Orthogonality of cosines** on `[−π, π]`. -/
lemma integral_cos_mul_cos (h k : ℤ) :
    ∫ ω in -π..π, cos (h * ω) * cos (k * ω)
      = π * ((if h = k then 1 else 0) + (if h = -k then 1 else 0)) := by
  have hrw : (fun ω : ℝ => cos (h * ω) * cos (k * ω))
      = fun ω => (cos (((h - k : ℤ) : ℝ) * ω) + cos (((h + k : ℤ) : ℝ) * ω)) / 2 := by
    funext ω
    push_cast
    rw [show ((h : ℝ) - k) * ω = h * ω - k * ω by ring,
      show ((h : ℝ) + k) * ω = h * ω + k * ω by ring, cos_sub, cos_add]
    ring
  have c1 : Continuous fun ω : ℝ => cos (((h - k : ℤ) : ℝ) * ω) := by fun_prop
  have c2 : Continuous fun ω : ℝ => cos (((h + k : ℤ) : ℝ) * ω) := by fun_prop
  rw [hrw, intervalIntegral.integral_div,
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    integral_cos_int, integral_cos_int]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

/-- **Spectral inversion for MA(q)**: `∫_{−π}^{π} s(ω) cos(kω) dω = γ(k)`. -/
theorem maSpec_inversion (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (k : ℤ) :
    ∫ ω in -π..π, maSpec σ2 θ q ω * cos (k * ω) = maAutocov σ2 θ q k := by
  unfold maSpec
  have hrw : (fun ω : ℝ => 1 / (2 * π) *
      (∑ h ∈ Icc (-(q : ℤ)) q, maAutocov σ2 θ q h * cos (h * ω)) * cos (k * ω))
      = fun ω => 1 / (2 * π) *
        ∑ h ∈ Icc (-(q : ℤ)) q, maAutocov σ2 θ q h * (cos (h * ω) * cos (k * ω)) := by
    funext ω
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun h _ => (show Continuous fun x : ℝ =>
      maAutocov σ2 θ q h * (cos (h * x) * cos (k * x)) by fun_prop).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos]
  have hsplit : ∀ h : ℤ, maAutocov σ2 θ q h *
      (π * ((if h = k then 1 else 0) + (if h = -k then 1 else 0)))
      = π * ((if h = k then maAutocov σ2 θ q h else 0) +
        (if h = -k then maAutocov σ2 θ q h else 0)) := fun h => by
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have heven : maAutocov σ2 θ q (-k) = maAutocov σ2 θ q k := by
    simp [maAutocov, Int.natAbs_neg]
  have hm1 : k ∈ Icc (-(q : ℤ)) q ↔ |k| ≤ q := by rw [Finset.mem_Icc, abs_le]
  have hm2 : -k ∈ Icc (-(q : ℤ)) q ↔ |k| ≤ q := by rw [Finset.mem_Icc, abs_le]; omega
  have hπ : (2 * π) ≠ 0 := by positivity
  by_cases hk : |k| ≤ (q : ℤ)
  · simp only [hm1.mpr hk, hm2.mpr hk, ↓reduceIte, heven]
    field_simp
    ring
  · simp only [hm1, hm2, hk, ↓reduceIte, add_zero, mul_zero]
    exact (maAutocov_cutoff σ2 θ hq (by omega)).symm

/-- **Non-vacuity: MA(1).** For `x_t = ε_t + b ε_{t−1}` (`σ² = 1`) the spectrum recovers
`γ(1) = b` and `γ(2) = 0`. -/
theorem ma1_inversion_witness (b : ℝ) :
    ∫ ω in -π..π, maSpec 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 ω *
      cos ((1 : ℤ) * ω) = b ∧
    ∫ ω in -π..π, maSpec 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 ω *
      cos ((2 : ℤ) * ω) = 0 := by
  have hq : ∀ j, 1 < j → (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) = 0 := fun j hj => by
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [maSpec_inversion 1 _ hq]; exact (ma1_witness b).2.2.2.1
  · rw [maSpec_inversion 1 _ hq]; exact (ma1_witness b).2.2.2.2.2 2 (by norm_num)

end Econ.TimeSeries.MA
