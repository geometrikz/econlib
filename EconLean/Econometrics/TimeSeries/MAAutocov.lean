/-
# Autocovariances of a finite moving average

Hamilton, *Time Series Analysis* (1994), §3.3 (eq. 3.3.12–3.3.13); Brockwell and Davis (1991),
§3.3 (eq. 3.3.1 with finitely many ψ's).

**The model.** A white noise `ε` with variance `σ²`: each `ε_t` is square integrable, has mean
zero, and `E[ε_s ε_t] = σ²` if `s = t` and `0` otherwise (`IsWhiteNoise`). The MA(q) process is
`x_t = Σ_{j ≤ q} θⱼ ε_{t−j}` (`maProc`), with `θⱼ = 0` for `j > q` (`θ₀` is not normalised;
take `θ₀ = 1` for the textbook model).

**The results.**

* `ma_mean` : `E[x_t] = 0`.
* `ma_integral_mul` : `E[x_t x_s] = σ² Σᵢ Σₖ θᵢ θₖ [t − i = s − k]` (general expansion).
* `ma_autocov` : **the MA(q) process is second-moment stationary with autocovariance
  `γ(h) = σ² Σ_{j ≤ q} θⱼ θ_{j+|h|}`** (`Autocov` of `YuleWalker.lean`, i.e.
  `E[x_t x_s] = γ(t − s)`; when `μ` is a probability measure the mean is zero by `ma_mean`, so
  these are covariances).
* `maAutocov_zero` : `γ(0) = σ² Σⱼ θⱼ²`.
* `maAutocov_cutoff` : **`γ(h) = 0` for `|h| > q`** (the MA(q) autocorrelation cutoff).
* `maAutocov_last` : `γ(q) = σ² θ₀ θ_q`, so the cutoff is sharp when `σ² θ₀ θ_q ≠ 0`.
* `ma1_witness` : with Rademacher white noise (`σ² = 1`), the MA(1) `x_t = ε_t + b ε_{t−1}` has
  `γ(0) = 1 + b²`, `γ(±1) = b`, `γ(h) = 0` for `|h| ≥ 2`.

**Scope.** Finite MA only; the MA(∞) version `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}` for bounded white
noise is in `LinearProcessAutocov.lean`; the general L² version is not formalised.
-/
module

public import EconLean.Econometrics.TimeSeries.YuleWalker
public import EconLean.Econometrics.TimeSeries.WhiteNoise

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- White noise with variance `σ²`: square-integrable, mean-zero, uncorrelated. -/
def IsWhiteNoise (μ : Measure Ω) (ε : ℤ → Ω → ℝ) (σ2 : ℝ) : Prop :=
  (∀ t, MemLp (ε t) 2 μ) ∧ (∀ t, ∫ ω, ε t ω ∂μ = 0) ∧
    ∀ s t, ∫ ω, ε s ω * ε t ω ∂μ = if s = t then σ2 else 0

/-- The MA(q) process `x_t = Σ_{j ≤ q} θⱼ ε_{t−j}`. -/
def maProc (θ : ℕ → ℝ) (q : ℕ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ j ∈ range (q + 1), θ j * ε (t - j) ω

/-- The MA(q) autocovariance `γ(h) = σ² Σ_{j ≤ q} θⱼ θ_{j+|h|}`. -/
def maAutocov (σ2 : ℝ) (θ : ℕ → ℝ) (q : ℕ) (h : ℤ) : ℝ :=
  σ2 * ∑ j ∈ range (q + 1), θ j * θ (j + h.natAbs)

lemma integrable_noise_mul {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) (s t : ℤ) :
    Integrable (fun ω => ε s ω * ε t ω) μ :=
  (hε.1 s).integrable_mul (hε.1 t)

lemma integrable_noise {ε : ℤ → Ω → ℝ} {σ2 : ℝ} [IsFiniteMeasure μ] (hε : IsWhiteNoise μ ε σ2)
    (t : ℤ) : Integrable (ε t) μ :=
  (hε.1 t).integrable one_le_two

/-- **Mean zero.** -/
theorem ma_mean [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2)
    (θ : ℕ → ℝ) (q : ℕ) (t : ℤ) : ∫ ω, maProc θ q ε t ω ∂μ = 0 := by
  unfold maProc
  rw [integral_finsetSum _ fun j _ => (integrable_noise hε _).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, hε.2.1, mul_zero]

/-- **General expansion**: `E[x_t x_s] = σ² Σᵢ Σₖ θᵢ θₖ [t − i = s − k]`. -/
theorem ma_integral_mul {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2)
    (θ : ℕ → ℝ) (q : ℕ) (t s : ℤ) :
    ∫ ω, maProc θ q ε t ω * maProc θ q ε s ω ∂μ =
      ∑ i ∈ range (q + 1), ∑ k ∈ range (q + 1),
        θ i * θ k * (if t - i = s - k then σ2 else 0) := by
  unfold maProc
  have hexp : (fun ω => (∑ i ∈ range (q + 1), θ i * ε (t - i) ω) *
      ∑ k ∈ range (q + 1), θ k * ε (s - k) ω) = fun ω => ∑ i ∈ range (q + 1),
        ∑ k ∈ range (q + 1), θ i * θ k * (ε (t - i) ω * ε (s - k) ω) := by
    funext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => (integrable_noise_mul hε _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_noise_mul hε _ _).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, hε.2.2]

/-- The double sum collapses for `s = t + n`. -/
lemma double_sum_collapse (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) (σ2 : ℝ) (t : ℤ)
    (n : ℕ) :
    ∑ i ∈ range (q + 1), ∑ k ∈ range (q + 1),
        θ i * θ k * (if t - i = (t + n) - k then σ2 else 0) =
      σ2 * ∑ j ∈ range (q + 1), θ j * θ (j + n) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (i + n)]
  · have : (t - (i : ℤ) = t + n - ((i + n : ℕ) : ℤ)) := by push_cast; ring
    simp only [this, ↓reduceIte]
    ring
  · intro k _ hk
    have : ¬ (t - (i : ℤ) = t + n - (k : ℤ)) := by omega
    simp only [this, ↓reduceIte, mul_zero]
  · intro hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [hq (i + n) (by omega)]
    simp

/-- **MA(q) autocovariances**: `E[x_t x_s] = γ(t − s)` with `γ(h) = σ² Σⱼ θⱼ θ_{j+|h|}`. -/
theorem ma_autocov {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2)
    (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) :
    Autocov μ (maProc θ q ε) (maAutocov σ2 θ q) := by
  have key : ∀ t (n : ℕ), ∫ ω, maProc θ q ε t ω * maProc θ q ε (t + n) ω ∂μ
      = σ2 * ∑ j ∈ range (q + 1), θ j * θ (j + n) := fun t n => by
    rw [ma_integral_mul hε, double_sum_collapse θ hq]
  intro t s
  rcases le_total t s with hts | hts
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, s = t + n := ⟨(s - t).toNat, by omega⟩
    subst hn
    rw [key, maAutocov, show t - (t + (n : ℤ)) = -(n : ℤ) by ring, Int.natAbs_neg,
      Int.natAbs_natCast]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
    subst hn
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _), key, maAutocov,
      show s + (n : ℤ) - s = (n : ℤ) by ring, Int.natAbs_natCast]

/-- **Variance**: `γ(0) = σ² Σⱼ θⱼ²`. -/
theorem maAutocov_zero (σ2 : ℝ) (θ : ℕ → ℝ) (q : ℕ) :
    maAutocov σ2 θ q 0 = σ2 * ∑ j ∈ range (q + 1), θ j ^ 2 := by
  simp [maAutocov, sq]

/-- **Cutoff**: `γ(h) = 0` for `|h| > q`. -/
theorem maAutocov_cutoff (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) {h : ℤ}
    (hh : (q : ℤ) < |h|) : maAutocov σ2 θ q h = 0 := by
  unfold maAutocov
  rw [Int.abs_eq_natAbs] at hh
  rw [Finset.sum_eq_zero fun j _ => by rw [hq (j + h.natAbs) (by omega), mul_zero], mul_zero]

/-- **Sharpness of the cutoff**: `γ(q) = σ² θ₀ θ_q`. -/
theorem maAutocov_last (σ2 : ℝ) (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0) :
    maAutocov σ2 θ q q = σ2 * (θ 0 * θ q) := by
  unfold maAutocov
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Int.natAbs_natCast, hq (j + q) (by omega), mul_zero]
  · simp

/-- **Non-vacuity.** With Rademacher white noise on `coins ℤ` (`σ² = 1`), the MA(1)
`x_t = ε_t + b ε_{t−1}` is stationary with `γ(0) = 1 + b²`, `γ(±1) = b` and `γ(h) = 0` for
`|h| ≥ 2`. -/
theorem ma1_witness (b : ℝ) :
    IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 ∧
    Autocov (WhiteNoise.coins ℤ)
      (maProc (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1
        (fun t => WhiteNoise.rad t))
      (maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1) ∧
    maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 0 = 1 + b ^ 2 ∧
    maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 1 = b ∧
    maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 (-1) = b ∧
    ∀ h : ℤ, 2 ≤ |h| →
      maAutocov 1 (fun j => if j = 0 then 1 else if j = 1 then b else 0) 1 h = 0 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hq : ∀ j, 1 < j → (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) = 0 := fun j hj => by
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  refine ⟨hwn, ma_autocov hwn _ hq, ?_, ?_, ?_, fun h hh =>
    maAutocov_cutoff 1 _ hq (by push_cast; omega)⟩
  · simp [maAutocov, Finset.sum_range_succ]; ring
  · simp [maAutocov]
  · simp [maAutocov]

end Econ.TimeSeries.MA
