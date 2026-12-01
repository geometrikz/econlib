/-
# The causal AR process satisfies the Yule–Walker equations

Hamilton, *Time Series Analysis* (1994), §3.4 (eq. 3.4.29–3.4.30); Brockwell and Davis (1991),
§3.3 and §8.1.

`YuleWalker.lean` derives the Yule–Walker equations from *assumed* second-moment stationarity and
innovation orthogonality. Here both assumptions are **proved** for the causal solution of an AR
driven by bounded white noise, so the equations hold unconditionally under the root condition.

* `linProc_cross` : for the linear process `x_s = Σⱼ ψⱼ ε_{s−j}`,
  `E[ε_u x_s] = σ² ψ_{s−u}` if `u ≤ s` and `0` if `u > s`.
* `linProc_innovation` : hence `Innovation` (of `YuleWalker.lean`) holds with variance `σ² ψ₀`.
* `ar_causal_yule_walker` : under the root condition, the causal AR(p+1) solution
  `x_t = Σⱼ ψⱼ ε_{t−j}` (`ψ = psiW φ δ₀`, `ψ₀ = 1`) satisfies `IsAR`, `Autocov` with
  `γ = linAutocov σ² ψ`, `Innovation` with `σ²`, and therefore the **Yule–Walker equations**
  `γ(h) = Σⱼ φⱼ γ(h − 1 − j)` (`h ≥ 1`), `γ(0) = Σⱼ φⱼ γ(1 + j) + σ²`, and the Toeplitz system
  `Γ φ = (γ(1), …, γ(p+1))`.
* `ar1_yule_walker_witness` : for `φ = 1/2` with Rademacher noise, the hypotheses hold and
  `γ(1) = γ(0)/2`, `(1 − 1/4) γ(0) = 1` (i.e. `γ(0) = 4/3`).

**Scope.** Bounded white noise only (excludes Gaussian noise), on a finite measure space.
-/
module

public import EconLean.Econometrics.TimeSeries.ARMAAutocov

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Filter Topology Matrix Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

/-- The truncated cross moment `E[ε_u xᴺ_s] = Σ_{j ≤ N} ψⱼ σ² [u = s − j]`. -/
lemma integral_noise_mul_maProc {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2)
    (ψ : ℕ → ℝ) (N : ℕ) (u s : ℤ) :
    ∫ ω, ε u ω * maProc (truncW ψ N) N ε s ω ∂μ
      = ∑ j ∈ range (N + 1), ψ j * (if u = s - j then σ2 else 0) := by
  have hexp : (fun ω => ε u ω * maProc (truncW ψ N) N ε s ω)
      = fun ω => ∑ j ∈ range (N + 1), ψ j * (ε u ω * ε (s - j) ω) := by
    funext ω
    rw [maProc_truncW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum _ fun j _ => (integrable_noise_mul hε _ _).const_mul _]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hε.2.2]

/-- The truncated cross moment is eventually `σ² ψ_{s−u} [u ≤ s]`. -/
lemma sum_cross_eq (ψ : ℕ → ℝ) (σ2 : ℝ) (u s : ℤ) {N : ℕ} (hN : (s - u).toNat ≤ N) :
    ∑ j ∈ range (N + 1), ψ j * (if u = s - j then σ2 else 0)
      = if u ≤ s then σ2 * ψ (s - u).toNat else 0 := by
  split_ifs with hus
  · rw [Finset.sum_eq_single (s - u).toNat]
    · have : u = s - (((s - u).toNat : ℕ) : ℤ) := by omega
      simp only [← this, ↓reduceIte]
      ring
    · intro j _ hj
      have : ¬ (u = s - (j : ℤ)) := by omega
      simp only [this, ↓reduceIte, mul_zero]
    · intro h; simp only [Finset.mem_range] at h; omega
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ (u = s - (j : ℤ)) := by omega
    simp only [this, ↓reduceIte, mul_zero]

/-- **Cross moments of a linear process with its noise**: `E[ε_u x_s] = σ² ψ_{s−u}` for
`u ≤ s` and `0` for `u > s`. -/
theorem linProc_cross [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) (u s : ℤ) :
    ∫ ω, ε u ω * linProc ψ ε s ω ∂μ = if u ≤ s then σ2 * ψ (s - u).toNat else 0 := by
  set M := (∑' j, |ψ j|) * K
  have hlim : Tendsto (fun N => ∫ ω, ε u ω * maProc (truncW ψ N) N ε s ω ∂μ) atTop
      (𝓝 (∫ ω, ε u ω * linProc ψ ε s ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * M) (fun N => ?_)
      (integrable_const _) (fun N => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · exact (hε.1 u).aestronglyMeasurable.mul (aestronglyMeasurable_maProc hε _ _ _)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK u ω) (abs_maProc_truncW_le hψ hK N s ω) (abs_nonneg _)
        ((abs_nonneg _).trans (hK u ω))
    · exact tendsto_const_nhds.mul (tendsto_maProc_truncW hψ hK s ω)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (s - u).toNat] with N hN
  rw [integral_noise_mul_maProc hε, sum_cross_eq ψ σ2 u s hN]

/-- **Innovation orthogonality of a linear process**: `E[ε_t x_s] = 0` for `s < t` and
`E[ε_t x_t] = σ² ψ₀`. -/
theorem linProc_innovation [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) : Innovation μ (linProc ψ ε) ε (σ2 * ψ 0) := by
  refine ⟨fun t s hst => ?_, fun t => ?_⟩
  · rw [linProc_cross hε hK hψ]
    simp only [show ¬ t ≤ s by omega, ↓reduceIte]
  · rw [linProc_cross hε hK hψ]
    simp

/-- `ψ₀ = 1` for a pure AR. -/
lemma psiW_delta0_zero (φ : Fin (p + 1) → ℝ) : ARMA.psiW φ ARMA.delta0 0 = 1 := by
  rw [ARMA.psiW_eq]
  simp [ARMA.delta0]

/-- **The causal AR(p+1) satisfies the Yule–Walker equations.** Under the root condition and
with bounded white noise on a finite measure space, `x_t = Σⱼ ψⱼ ε_{t−j}` satisfies the AR
recursion, has autocovariance `γ = linAutocov σ² ψ`, satisfies the innovation conditions with
variance `σ²`, and hence `γ(h) = Σⱼ φⱼ γ(h − 1 − j)` for `h ≥ 1`,
`γ(0) = Σⱼ φⱼ γ(1 + j) + σ²`, and `Γ φ = (γ(1), …, γ(p+1))`. -/
theorem ar_causal_yule_walker [IsFiniteMeasure μ] {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) :
    IsAR φ (linProc (ARMA.psiW φ ARMA.delta0) ε) ε ∧
    Autocov μ (linProc (ARMA.psiW φ ARMA.delta0) ε) (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) ∧
    Innovation μ (linProc (ARMA.psiW φ ARMA.delta0) ε) ε σ2 ∧
    (∀ h : ℤ, 1 ≤ h → linAutocov σ2 (ARMA.psiW φ ARMA.delta0) h
      = ∑ j : Fin (p + 1), φ j * linAutocov σ2 (ARMA.psiW φ ARMA.delta0) (h - 1 - j)) ∧
    linAutocov σ2 (ARMA.psiW φ ARMA.delta0) 0
      = ∑ j : Fin (p + 1), φ j * linAutocov σ2 (ARMA.psiW φ ARMA.delta0) (1 + j) + σ2 ∧
    toeplitz (linAutocov σ2 (ARMA.psiW φ ARMA.delta0)) *ᵥ φ
      = fun i : Fin (p + 1) => linAutocov σ2 (ARMA.psiW φ ARMA.delta0) ((i : ℤ) + 1) := by
  set ψ := ARMA.psiW φ ARMA.delta0
  have hψ : Summable fun j => |ψ j| := ARMA.summable_psiW_ar_of_roots hroots
  have hAR : IsAR φ (linProc ψ ε) ε := fun t ω => by
    have := ARMA.ar_ma_isARMA_of_roots hroots (ε := fun t => ε t ω) (fun t => hK t ω) t
    rw [zero_add] at this
    exact this
  have hγ := linProc_autocov hε hK hψ
  have hinn : Innovation μ (linProc ψ ε) ε σ2 := by
    have := linProc_innovation hε hK hψ
    rwa [show ψ 0 = 1 from psiW_delta0_zero φ, mul_one] at this
  have hL2 := memLp_linProc hε hK hψ
  have hxx : ∀ t s, Integrable (fun ω => linProc ψ ε t ω * linProc ψ ε s ω) μ :=
    fun t s => (hL2 t).integrable_mul (hL2 s)
  have hεx : ∀ t s, Integrable (fun ω => ε t ω * linProc ψ ε s ω) μ :=
    fun t s => (hε.1 t).integrable_mul (hL2 s)
  exact ⟨hAR, hγ, hinn, fun h hh => yule_walker hAR hγ hinn hxx hεx hh,
    yule_walker_zero hAR hγ hinn hxx hεx, (yule_walker_identify hAR hγ hinn hxx hεx).1⟩

/-- **Non-vacuity.** For `φ = 1/2` with Rademacher noise (`σ² = 1`, `|ε| ≤ 1`), the causal AR(1)
satisfies the AR recursion, stationarity and the innovation conditions (via
`ar_causal_yule_walker`), so `γ(1) = γ(0)/2` and `(1 − 1/4) γ(0) = 1`, i.e. `γ(0) = 4/3`. -/
theorem ar1_yule_walker_witness :
    IsAR (p := 0) (fun _ => (1 / 2 : ℝ))
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0)
        (fun t => WhiteNoise.rad t)) (fun t => WhiteNoise.rad t) ∧
    Autocov (WhiteNoise.coins ℤ)
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0)
        (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0)) ∧
    Innovation (WhiteNoise.coins ℤ)
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0)
        (fun t => WhiteNoise.rad t)) (fun t => WhiteNoise.rad t) 1 ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0) 1
      = 1 / 2 * linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0) 0 ∧
    (1 - (1 / 2 : ℝ) ^ 2) * linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) ARMA.delta0) 0
      = 1 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  obtain ⟨hAR, hγ, hinn, hyw, hyw0, -⟩ :=
    ar_causal_yule_walker ARMA.psi_summable_witness.1 hwn hK
  refine ⟨hAR, hγ, hinn, ?_, ?_⟩
  · have := hyw 1 le_rfl
    simpa using this
  · have h1 := hyw 1 le_rfl
    simp at h1 hyw0
    rw [h1] at hyw0
    linarith

end Econ.TimeSeries.MA
