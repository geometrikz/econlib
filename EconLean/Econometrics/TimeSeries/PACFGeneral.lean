/-
# The partial autocorrelation function of any order, and the AR(p) cutoff

Hamilton, *Time Series Analysis* (1994), §4.8 (eq. 4.8.6: the PACF `α_m^{(m)}` is the last
coefficient of the population regression of `x_t` on `x_{t−1}, …, x_{t−m}`, i.e. the last entry of
`Γ_m⁻¹ (γ(1), …, γ(m))`, and `α_m^{(m)} = 0` for `m > p` in an AR(p)); Brockwell and Davis (1991),
§3.4 (Definition 3.4.2, Example 3.4.1).

For `m ∈ ℕ`, the lag-`(m+1)` partial autocorrelation is

  `pacf γ m = (Γ_{m+1}⁻¹ (γ(1), …, γ(m+1)))_{m+1}`,  `Γ_{m+1} = [γ(i − j)]_{i,j ≤ m}`

(`pacf`; `Γ⁻¹` is Mathlib's `Matrix.inv`, which is `0` for a singular matrix, so `pacf` is the
PACF only when `Γ_{m+1}` is invertible).

* `pacf_of_solution` : if `Γ_{m+1}` is invertible and `Γ_{m+1} a = (γ(1), …, γ(m+1))`, then
  `pacf γ m = a_{m+1}`.
* `pacf_zero` : `pacf γ 0 = γ(1)/γ(0) = ρ(1)` when `γ(0) ≠ 0`.
* `pacf_one` : `pacf γ 1 = pacf2 γ` when `γ` is even, `γ(0) ≠ 0` and `ρ(1)² ≠ 1`.
* `ar_causal_pacf` : **for the causal autoregression with `p + 1` lags (coefficients
  `φ₁, …, φ_{p+1}`, `Fin (p + 1)` indexing as in `YuleWalker.lean`, i.e. an AR(p+1)) with bounded white noise of variance `σ² > 0`, and every order
  `m ≥ p`: `pacf γ m = φ_{p+1}` if `m = p` and `0` if `m > p`.** The PACF cuts off after the
  AR order. Positive definiteness of every `Γ` (`toeplitz_posDef`) supplies invertibility, so no
  rank hypothesis is needed.
* `ar2_pacf_witness` : the causal AR(2) with `φ = (5/6, −1/6)` and Rademacher noise has
  `α₁ = 5/7`, `α₂ = −1/6` and `α_m = 0` for every `m ≥ 3`.
-/
module

public import EconLean.Econometrics.TimeSeries.PACF3
public import EconLean.Econometrics.TimeSeries.YuleWalkerPD

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Matrix Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The partial autocorrelation at lag `m + 1`: the last entry of `Γ_{m+1}⁻¹ (γ(1), …, γ(m+1))`.
It is the PACF only when `Γ_{m+1}` is invertible (Mathlib's inverse of a singular matrix is `0`). -/
noncomputable def pacf (γ : ℤ → ℝ) (m : ℕ) : ℝ :=
  ((toeplitz (p := m) γ)⁻¹ *ᵥ fun i : Fin (m + 1) => γ ((i : ℤ) + 1)) (Fin.last m)

/-- **`pacf` is the last coefficient of any solution of the Yule–Walker system.** -/
theorem pacf_of_solution {γ : ℤ → ℝ} {m : ℕ} (hu : IsUnit (toeplitz (p := m) γ).det)
    {a : Fin (m + 1) → ℝ} (ha : toeplitz γ *ᵥ a = fun i : Fin (m + 1) => γ ((i : ℤ) + 1)) :
    pacf γ m = a (Fin.last m) := by
  unfold pacf
  rw [← ha, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- **Lag 1**: `α₁ = ρ(1)`. -/
theorem pacf_zero {γ : ℤ → ℝ} (h0 : γ 0 ≠ 0) : pacf γ 0 = acf γ 1 := by
  have hu : IsUnit (toeplitz (p := 0) γ).det := by
    rw [det_fin_one]; simpa [toeplitz] using h0.isUnit
  rw [pacf_of_solution hu (a := fun _ => γ 1 / γ 0)]
  · rfl
  · funext i
    fin_cases i
    simp [toeplitz, mulVec, dotProduct]
    field_simp

/-- **Lag 2**: `α₂ = pacf2 γ`. -/
theorem pacf_one {γ : ℤ → ℝ} (heven : γ (-1) = γ 1) (h0 : γ 0 ≠ 0) (hne : acf γ 1 ^ 2 ≠ 1) :
    pacf γ 1 = pacf2 γ := by
  have hd : 1 - acf γ 1 ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdet : (toeplitz (p := 1) γ).det = γ 0 ^ 2 * (1 - acf γ 1 ^ 2) := by
    rw [det_fin_two]
    simp only [toeplitz, of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      sub_self, zero_sub, sub_zero, heven, acf]
    field_simp
  have hu : IsUnit (toeplitz (p := 1) γ).det := by
    rw [hdet]; exact (mul_ne_zero (pow_ne_zero 2 h0) hd).isUnit
  rw [pacf_of_solution hu (a := ![dl21 γ, pacf2 γ])]
  · rfl
  · have hd' : γ 0 ^ 2 - γ 1 ^ 2 ≠ 0 := by
      intro h; apply hd
      unfold acf; field_simp; linear_combination h
    funext i
    fin_cases i <;>
    · simp [toeplitz, mulVec, dotProduct, Fin.sum_univ_succ, heven]
      unfold dl21 pacf2 acf
      field_simp
      ring

/-- Padding `φ : Fin (p + 1) → ℝ` by zeros to `ℕ`. -/
noncomputable def padCoef {p : ℕ} (φ : Fin (p + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j < p + 1 then φ ⟨j, h⟩ else 0

lemma sum_padCoef {p m : ℕ} (hm : p ≤ m) (φ : Fin (p + 1) → ℝ) (f : ℕ → ℝ) :
    ∑ j : Fin (m + 1), padCoef φ j * f j = ∑ j : Fin (p + 1), φ j * f j := by
  have e : ∑ j : Fin (p + 1), φ j * f j = ∑ j : Fin (p + 1), padCoef φ j * f j :=
    Finset.sum_congr rfl fun j _ => by simp only [padCoef, j.isLt, ↓reduceDIte]
  rw [e, Fin.sum_univ_eq_sum_range (fun j => padCoef φ j * f j) (m + 1),
    Fin.sum_univ_eq_sum_range (fun j => padCoef φ j * f j) (p + 1)]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range, not_lt] at hj
  simp only [padCoef, show ¬ j < p + 1 by omega, ↓reduceDIte, zero_mul]

/-- **The PACF of a causal autoregression with `p + 1` lags cuts off**: for `m ≥ p`, `α_{m+1} = φ_{p+1}` if `m = p` and
`0` otherwise. -/
theorem ar_causal_pacf [IsFiniteMeasure μ] {p : ℕ} {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (hσ : 0 < σ2) {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) {m : ℕ} (hm : p ≤ m) :
    pacf (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) m
      = if m = p then φ (Fin.last p) else 0 := by
  obtain ⟨-, hγ, hinn, hyw, -, -⟩ := ar_causal_yule_walker hroots hε hK
  set ψ := ARMA.psiW φ ARMA.delta0
  set γ := linAutocov σ2 ψ
  have hψ : Summable fun j => |ψ j| := ARMA.summable_psiW_ar_of_roots hroots
  have hL2 := memLp_linProc hε hK hψ
  have hxx : ∀ t s, Integrable (fun ω => linProc ψ ε t ω * linProc ψ ε s ω) μ :=
    fun t s => (hL2 t).integrable_mul (hL2 s)
  have hεx : ∀ t s, Integrable (fun ω => ε t ω * linProc ψ ε s ω) μ :=
    fun t s => (hε.1 t).integrable_mul (hL2 s)
  have hu : IsUnit (toeplitz (p := m) γ).det :=
    (isUnit_iff_isUnit_det _).mp (toeplitz_posDef hγ hinn hxx hεx hσ m).isUnit
  have hsol : toeplitz γ *ᵥ (fun j : Fin (m + 1) => padCoef φ j)
      = fun i : Fin (m + 1) => γ ((i : ℤ) + 1) := by
    funext i
    rw [hyw ((i : ℤ) + 1) (by omega)]
    simp only [toeplitz, mulVec, dotProduct, of_apply]
    have := sum_padCoef hm φ (fun j => γ ((i : ℤ) - j))
    rw [show (∑ j : Fin (m + 1), γ ((i : ℤ) - (j : ℕ)) * padCoef φ j)
        = ∑ j : Fin (m + 1), padCoef φ j * γ ((i : ℤ) - (j : ℕ)) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, this]
    exact Finset.sum_congr rfl fun j _ => by congr 2; ring
  rw [pacf_of_solution hu hsol]
  simp only [padCoef, Fin.val_last]
  by_cases e : m = p
  · subst e; simp [Fin.last]
  · simp only [show ¬ m < p + 1 by omega, ↓reduceDIte, e, ↓reduceIte]

/-- **Non-vacuity: a causal AR(2).** For `φ = (5/6, −1/6)` with Rademacher noise, the process
solves the AR(2) recursion, has mean zero and autocovariance `γ`, and its PACF is `α₁ = 5/7`, `α₂ = −1/6`,
`α_m = 0` for every `m ≥ 3`. -/
theorem ar2_pacf_witness :
    IsAR ar2φ (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (fun t => WhiteNoise.rad t) ∧
    (∀ t, ∫ ω, linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t) t ω
      ∂(WhiteNoise.coins ℤ) = 0) ∧
    Autocov (WhiteNoise.coins ℤ) (linProc (ARMA.psiW ar2φ ARMA.delta0) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) ∧
    pacf (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) 0 = 5 / 7 ∧
    pacf (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) 1 = -1 / 6 ∧
    ∀ m, 2 ≤ m → pacf (linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0)) m = 0 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  obtain ⟨hAR, hmean, hAC, h1, r1, -⟩ := ar2_acf_witness
  have h0 : linAutocov 1 (ARMA.psiW ar2φ ARMA.delta0) 0 ≠ 0 := by linarith
  refine ⟨hAR, hmean, hAC, by rw [pacf_zero h0, r1], ?_, fun m hm => ?_⟩
  · have h := ar_causal_pacf ar2_lagPoly_roots hwn one_pos hK (m := 1) le_rfl
    rw [h]; simp [ar2φ, Fin.last]
  · have h := ar_causal_pacf ar2_lagPoly_roots hwn one_pos hK (m := m) (by omega)
    rw [h]; simp only [show m ≠ 1 by omega, ↓reduceIte]

end Econ.TimeSeries.MA
