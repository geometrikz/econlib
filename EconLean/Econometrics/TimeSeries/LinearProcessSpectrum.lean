/-
# The spectral density of a linear process

Hamilton, *Time Series Analysis* (1994), §6.1 (eq. 6.1.14,
`s(ω) = (σ²/2π) ψ(e^{−iω}) ψ(e^{iω})`); Brockwell and Davis (1991), §4.4 (Theorem 4.4.1).

For the linear process `x_t = Σⱼ ψⱼ ε_{t−j}` with `Σ |ψⱼ| < ∞` and white noise of variance `σ²`,
the autocovariance is `γ = linAutocov σ² ψ` (`linProc_autocov`), and its spectrum
`s(ω) = (1/2π)(γ(0) + 2 Σ_{h ≥ 1} γ(h) cos(hω))` (`specOf`) is

  **`s(ω) = (σ²/2π) |ψ(e^{−iω})|² = (σ²/2π) ((Σⱼ ψⱼ cos jω)² + (Σⱼ ψⱼ sin jω)²)`**
  (`linProc_specOf`).

The proof truncates `ψ` at lag `N`. The truncation is an MA(N), whose spectrum is
`(σ²/2π)|ψᴺ(e^{−iω})|²` (`specOf_eq_maSpec`, `maSpec_eq`). Letting `N → ∞`, the autocovariance
tails are dominated by `|σ²| Σⱼ |ψⱼ| |ψ_{j+h}|`, which is summable in `h`
(`summable_abs_cross`), so Tannery's theorem passes the limit through the cosine series. Only the
real form is stated; the complex modulus form follows from `|z|² = (Re z)² + (Im z)²`.

* `linProc_specOf_nonneg` : the spectrum of every such linear process is nonnegative.
* `zeta_spec_witness` : for `ψⱼ = 1/(j+1)²` (not an ARMA) with Rademacher noise, `γ` is the
  process's autocovariance, `s ≥ 0`, and `s(0) = (1/2π)(π²/6)² = π³/72`.
-/
module

public import EconLean.Econometrics.TimeSeries.ARMASpectralInversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

namespace Econ.TimeSeries.MA

open Real Finset Filter Topology Econ.TimeSeries.YuleWalker

lemma abs_le_tsum_abs {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (i : ℕ) :
    |ψ i| ≤ ∑' j, |ψ j| := by
  simpa using hψ.sum_le_tsum {i} fun _ _ => abs_nonneg _

/-- `Σ_{h ≥ 0} Σⱼ |ψⱼ| |ψ_{j+h+1}|` converges (it is at most `(Σ |ψ|)²`). -/
lemma summable_abs_cross {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) :
    Summable fun h : ℕ => ∑' j : ℕ, |ψ j| * |ψ (j + (h + 1))| := by
  set B := ∑' j, |ψ j|
  have hshift : ∀ j, Summable fun h : ℕ => |ψ (j + (h + 1))| := fun j => by
    have := (summable_nat_add_iff (j + 1)).mpr hψ
    simpa only [show ∀ h, h + (j + 1) = j + (h + 1) from fun h => by omega] using this
  have hrow : ∀ h : ℕ, Summable fun j : ℕ => |ψ j| * |ψ (j + (h + 1))| := fun h => by
    have hB : ∀ i, |ψ i| ≤ B := fun i => by
      simpa using hψ.sum_le_tsum {i} fun _ _ => abs_nonneg _
    refine (hψ.mul_right B).of_nonneg_of_le (fun j => by positivity) fun j => ?_
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  refine summable_of_sum_range_le (c := B * B) (fun h => tsum_nonneg fun j => by positivity)
    fun M => ?_
  rw [← Summable.tsum_finsetSum fun h _ => hrow h]
  have hle : ∀ j, ∑ h ∈ range M, |ψ j| * |ψ (j + (h + 1))| ≤ |ψ j| * B := fun j => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ∑ h ∈ range M, |ψ (j + (h + 1))| ≤ ∑' h, |ψ (j + (h + 1))| :=
          (hshift j).sum_le_tsum _ fun _ _ => abs_nonneg _
      _ ≤ B := by
          have h2 := hψ.sum_add_tsum_nat_add (j + 1)
          have h3 : 0 ≤ ∑ i ∈ range (j + 1), |ψ i| := sum_nonneg fun _ _ => abs_nonneg _
          simp only [show ∀ h, h + (j + 1) = j + (h + 1) from fun h => by omega] at h2
          linarith
  calc ∑' j, ∑ h ∈ range M, |ψ j| * |ψ (j + (h + 1))| ≤ ∑' j, |ψ j| * B :=
        ((hψ.mul_right B).of_nonneg_of_le (fun j => sum_nonneg fun _ _ => by positivity)
          hle).tsum_le_tsum hle (hψ.mul_right B)
    _ = B * B := by rw [tsum_mul_right]

/-- **Spectrum of a linear process**: `s(ω) = (σ²/2π)((Σ ψⱼ cos jω)² + (Σ ψⱼ sin jω)²)`. -/
theorem linProc_specOf (σ2 : ℝ) {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (ω : ℝ) :
    specOf (linAutocov σ2 ψ) ω = σ2 / (2 * π) *
      ((∑' j : ℕ, ψ j * cos (j * ω)) ^ 2 + (∑' j : ℕ, ψ j * sin (j * ω)) ^ 2) := by
  -- the MA(N) truncations
  set γN : ℕ → ℤ → ℝ := fun N => maAutocov σ2 (truncW ψ N) N with hγN
  have hγlim : ∀ n : ℕ, Tendsto (fun N => γN N n) atTop (𝓝 (linAutocov σ2 ψ n)) := fun n => by
    simp only [hγN, maAutocov, linAutocov, Int.natAbs_natCast]
    exact (tendsto_truncW_autocov hψ n).const_mul σ2
  -- left side: Tannery
  have hL : Tendsto (fun N => specOf (γN N) ω) atTop (𝓝 (specOf (linAutocov σ2 ψ) ω)) := by
    unfold specOf
    refine Tendsto.const_mul _ (Tendsto.add (by simpa using hγlim 0) (Tendsto.const_mul _ ?_))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun h : ℕ => |σ2| * ∑' j : ℕ, |ψ j| * |ψ (j + (h + 1))|)
      ((summable_abs_cross hψ).mul_left _) (fun h => ?_) (Eventually.of_forall fun N h => ?_)
    · have := (hγlim (h + 1)).mul_const (cos (((h : ℝ) + 1) * ω))
      simpa only [Nat.cast_add, Nat.cast_one] using this
    · simp only [hγN, maAutocov, Real.norm_eq_abs, abs_mul]
      have hn : ((h : ℤ) + 1).natAbs = h + 1 := by omega
      rw [hn]
      have hrow : Summable fun j : ℕ => |ψ j| * |ψ (j + (h + 1))| := by
        exact (hψ.mul_right (∑' i, |ψ i|)).of_nonneg_of_le (fun j => by positivity) fun j =>
          mul_le_mul_of_nonneg_left (abs_le_tsum_abs hψ _) (abs_nonneg _)
      calc |σ2| * |∑ j ∈ range (N + 1), truncW ψ N j * truncW ψ N (j + (h + 1))| *
            |cos (((h : ℝ) + 1) * ω)|
          ≤ |σ2| * |∑ j ∈ range (N + 1), truncW ψ N j * truncW ψ N (j + (h + 1))| * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
        _ ≤ |σ2| * ∑' j : ℕ, |ψ j| * |ψ (j + (h + 1))| := by
            rw [mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine le_trans ?_ (hrow.sum_le_tsum (range (N + 1)) fun _ _ => by positivity)
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul]
            refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _) <;>
              · simp only [truncW]; split_ifs <;> simp
  -- each truncation is an MA(N) spectrum
  have hM : ∀ N, specOf (γN N) ω = σ2 / (2 * π) *
      ((∑ j ∈ range (N + 1), ψ j * cos (j * ω)) ^ 2 +
        (∑ j ∈ range (N + 1), ψ j * sin (j * ω)) ^ 2) := fun N => by
    simp only [hγN]
    rw [specOf_eq_maSpec σ2 _ (truncW_vanish ψ N), maSpec_eq σ2 _ (truncW_vanish ψ N)]
    have e : ∀ j ∈ range (N + 1), truncW ψ N j = ψ j := fun j hj => by
      simp only [Finset.mem_range] at hj
      simp only [truncW, show j ≤ N by omega, ↓reduceIte]
    rw [Finset.sum_congr rfl fun j hj => by rw [e j hj],
      Finset.sum_congr rfl fun j hj => by rw [e j hj] (s₁ := range (N + 1))
        (f := fun j => truncW ψ N j * sin (j * ω))]
  -- right side: partial sums converge
  have hsc : Summable fun j : ℕ => ψ j * cos (j * ω) :=
    hψ.of_norm_bounded fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hss : Summable fun j : ℕ => ψ j * sin (j * ω) :=
    hψ.of_norm_bounded fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hC := hsc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hS := hss.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hR := ((hC.pow 2).add (hS.pow 2)).const_mul (σ2 / (2 * π))
  exact tendsto_nhds_unique hL (hR.congr fun N => by
    simp only [Function.comp_apply]; exact (hM N).symm)

/-- **The spectrum of a linear process is nonnegative** when `σ² ≥ 0`. -/
theorem linProc_specOf_nonneg {σ2 : ℝ} (hσ : 0 ≤ σ2) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) (ω : ℝ) : 0 ≤ specOf (linAutocov σ2 ψ) ω := by
  rw [linProc_specOf σ2 hψ]
  have : 0 < 2 * π := by positivity
  positivity

/-- `Σ_{j ≥ 0} 1/(j+1)² = π²/6`. -/
lemma hasSum_inv_succ_sq : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

/-- **Non-vacuity: a non-ARMA linear process.** With `ψⱼ = 1/(j+1)²` and Rademacher noise
(`σ² = 1`), `x_t = Σⱼ ε_{t−j}/(j+1)²` has mean zero and is stationary with autocovariance `linAutocov 1 ψ`, its
spectrum is `(1/2π)|ψ(e^{−iω})|² ≥ 0`, and `s(0) = (1/2π)(π²/6)² = π³/72`. -/
theorem zeta_spec_witness :
    (∀ t, ∫ ω, linProc (fun j => 1 / ((j : ℝ) + 1) ^ 2) (fun t => WhiteNoise.rad t) t ω
      ∂(WhiteNoise.coins ℤ) = 0) ∧
    Autocov (WhiteNoise.coins ℤ)
      (linProc (fun j => 1 / ((j : ℝ) + 1) ^ 2) (fun t => WhiteNoise.rad t))
      (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) ∧
    (∀ ω, specOf (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) ω = 1 / (2 * π) *
      ((∑' j : ℕ, cos (j * ω) / ((j : ℝ) + 1) ^ 2) ^ 2 +
        (∑' j : ℕ, sin (j * ω) / ((j : ℝ) + 1) ^ 2) ^ 2)) ∧
    (∀ ω, 0 ≤ specOf (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) ω) ∧
    specOf (linAutocov 1 fun j => 1 / ((j : ℝ) + 1) ^ 2) 0 = π ^ 3 / 72 := by
  have hψ : Summable fun j : ℕ => |1 / ((j : ℝ) + 1) ^ 2| := by
    have e : ∀ j : ℕ, |1 / ((j : ℝ) + 1) ^ 2| = 1 / ((j : ℝ) + 1) ^ 2 := fun j =>
      abs_of_nonneg (by positivity)
    simp_rw [e]
    exact hasSum_inv_succ_sq.summable
  have hwn := ar1_causal_witness.1
  have hK := ar1_causal_witness.2.1
  refine ⟨linProc_mean hwn hK hψ, linProc_autocov hwn hK hψ, fun ω => ?_, linProc_specOf_nonneg zero_le_one hψ, ?_⟩
  · rw [linProc_specOf 1 hψ]
    have e1 : ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 * cos (j * ω) = ∑' j : ℕ, cos (j * ω) / ((j : ℝ) + 1) ^ 2 :=
      tsum_congr fun j => by ring
    have e2 : ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 * sin (j * ω) = ∑' j : ℕ, sin (j * ω) / ((j : ℝ) + 1) ^ 2 :=
      tsum_congr fun j => by ring
    rw [e1, e2]
  · rw [linProc_specOf 1 hψ]
    simp only [mul_zero, cos_zero, mul_one, sin_zero, tsum_zero, hasSum_inv_succ_sq.tsum_eq]
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp
    ring

end Econ.TimeSeries.MA
