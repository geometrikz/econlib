/-
# Consistency of the Yule–Walker estimator

Brockwell and Davis (1991), §8.1–8.2 (Theorem 8.1.1: `φ̂ = Γ̂⁻¹ γ̂ → φ` given consistent sample
autocovariances); Hamilton, *Time Series Analysis* (1994), §5.7 and §7.2 (consistency by the
continuous mapping theorem).

For lags `0, …, m+1`, let `γ̂ₙ(h)` be any estimators of `γ(h)`, and let the Yule–Walker estimator
be `φ̂ₙ = Γ̂ₙ⁻¹ (γ̂ₙ(1), …, γ̂ₙ(m+1))`, where `Γ̂ₙ = [γ̂ₙ(i − j)]` (`ywEst`).

* `tendstoInMeasure_pi` : convergence in probability of a finite vector follows from convergence
  in probability of each coordinate.
* `yule_walker_consistent` : **if `γ̂ₙ(h) →p γ(h)` for every `|h| ≤ m + 1` and `Γ` is invertible,
  then `φ̂ₙ →p Γ⁻¹ (γ(1), …, γ(m+1))`.** By `yule_walker_unique` / `toeplitz_posDef`, for an AR
  process with nondegenerate innovations this limit is the true coefficient vector `φ`, and `Γ` is
  automatically invertible.
* `ar1_yw_consistent` : for the AR(1) autocovariances, **`γ̂ₙ(1)/γ̂ₙ(0) →p a`**.

**The probabilistic input is a hypothesis.** Consistency of the sample autocovariances
(an ergodic or weak law of large numbers for `x_t x_{t+h}`) is assumed, as for the uniform law
of large numbers in `Asymptotics/Extremum.lean`. For a concrete process it is proved here:

* `sampleAutocov` : `γ̂ₙ(h) = (1/n) Σ_{t < n} x_t x_{t+h}`.
* `integral_rad_mul_eq_zero` : for Rademacher noise, a coordinate that appears once has
  expectation zero against any function of other coordinates.
* `rad_sampleAutocov_zero`, `rad_sampleAutocov_one` : for Rademacher white noise `x_t = r_t`,
  `γ̂ₙ(0) = 1` for `n ≥ 1`, and `E[γ̂ₙ(1)²] = 1/n`, so `γ̂ₙ(1) →p 0` (Chebyshev).
* `rad_yw_witness` : white noise is the AR(1) with `a = 0`, and the Yule–Walker estimator
  `γ̂ₙ(1)/γ̂ₙ(0)` computed from the actual sample autocovariances converges in probability to `0`.
-/
module

public import EconLean.Econometrics.TimeSeries.Autocorrelation
public import EconLean.Econometrics.Asymptotics.Extremum

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix Econ.TimeSeries.YuleWalker
  Econ.Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Coordinatewise convergence in probability gives joint convergence** (finite products). -/
theorem tendstoInMeasure_pi {ι κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ k, PseudoMetricSpace (E k)] {l : Filter ι} {X : ι → Ω → ∀ k, E k} {c : ∀ k, E k}
    (h : ∀ k, TendstoInMeasure P (fun i ω => X i ω k) l (fun _ => c k)) :
    TendstoInMeasure P X l (fun _ => c) := by
  simp_rw [tendstoInMeasure_iff_dist] at h
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hsum := tendsto_finsetSum (Finset.univ : Finset κ) fun k _ => h k ε hε
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun i => (measure_mono fun ω hω => ?_).trans
      (measure_biUnion_finset_le Finset.univ _))
  simp only [Set.mem_ofPred_eq] at hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, exists_true_left]
  by_contra hall
  push Not at hall
  exact absurd hω (not_le.mpr ((dist_pi_lt_iff hε).mpr hall))

/-- The Yule–Walker estimator `Γ̂⁻¹ (γ̂(1), …, γ̂(m+1))` from autocovariance estimates `g`. -/
noncomputable def ywEst (m : ℕ) (g : ℤ → ℝ) : Fin (m + 1) → ℝ :=
  (toeplitz (p := m) g)⁻¹ *ᵥ fun i : Fin (m + 1) => g ((i : ℤ) + 1)

/-- **Consistency of the Yule–Walker estimator.** -/
theorem yule_walker_consistent {m : ℕ} {γ : ℤ → ℝ} (hu : IsUnit (toeplitz (p := m) γ).det)
    {γhat : ℕ → Ω → ℤ → ℝ}
    (hcons : ∀ h : ℤ, |h| ≤ m + 1 →
      TendstoInMeasure P (fun n ω => γhat n ω h) atTop (fun _ => γ h)) :
    TendstoInMeasure P (fun n ω => ywEst m (γhat n ω)) atTop (fun _ => ywEst m γ) := by
  set X : ℕ → Ω → (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    fun n ω => (fun i j => γhat n ω ((i : ℤ) - j), fun i => γhat n ω ((i : ℤ) + 1))
  have hX : TendstoInMeasure P X atTop
      (fun _ => ((fun i j => γ ((i : ℤ) - j)), fun i : Fin (m + 1) => γ ((i : ℤ) + 1))) := by
    refine tendstoInMeasure_prodMk (tendstoInMeasure_pi fun i => tendstoInMeasure_pi fun j => ?_)
      (tendstoInMeasure_pi fun i => ?_)
    · exact hcons _ (by rw [abs_le]; constructor <;> omega)
    · exact hcons _ (by rw [abs_le]; constructor <;> omega)
  set x0 : (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    ((fun (i j : Fin (m + 1)) => γ ((i : ℤ) - j)), fun i : Fin (m + 1) => γ ((i : ℤ) + 1)) with hx0
  have hinv := continuousAt_inv_of (k := Fin (m + 1)) (H₀ := x0.1) hu
  have hg : Continuous fun p : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × (Fin (m + 1) → ℝ) =>
      p.1 *ᵥ p.2 := continuous_fst.matrix_mulVec continuous_snd
  have hf : ContinuousAt (fun p : (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      ((Matrix.of p.1)⁻¹, p.2)) x0 :=
    (ContinuousAt.comp (g := fun H : Fin (m + 1) → Fin (m + 1) → ℝ => (Matrix.of H)⁻¹)
      (f := Prod.fst) (x := x0) hinv continuousAt_fst).prodMk continuousAt_snd
  have hq : ContinuousAt
      (fun p : (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        (Matrix.of p.1)⁻¹ *ᵥ p.2) x0 :=
    hg.continuousAt.comp (x := x0) hf
  exact tendstoInMeasure_comp_continuousAt hX hq

/-- **AR(1)**: the Yule–Walker estimator `γ̂(1)/γ̂(0)` is consistent for `a`. -/
theorem ar1_yw_consistent {σ2 : ℝ} (hσ : σ2 ≠ 0) {a : ℝ} (ha : |a| < 1)
    {γhat : ℕ → Ω → ℤ → ℝ}
    (h0 : TendstoInMeasure P (fun n ω => γhat n ω 0) atTop
      (fun _ => linAutocov σ2 (fun j => a ^ j) 0))
    (h1 : TendstoInMeasure P (fun n ω => γhat n ω 1) atTop
      (fun _ => linAutocov σ2 (fun j => a ^ j) 1)) :
    TendstoInMeasure P (fun n ω => γhat n ω 1 / γhat n ω 0) atTop (fun _ => a) := by
  have hγ0 : linAutocov σ2 (fun j => a ^ j) 0 ≠ 0 := by
    have h := ar1_acf hσ ha 0
    intro e; simp [acf, e] at h
  have hq : ContinuousAt (fun p : ℝ × ℝ => p.2 / p.1)
      (linAutocov σ2 (fun j => a ^ j) 0, linAutocov σ2 (fun j => a ^ j) 1) :=
    (continuousAt_snd.div continuousAt_fst hγ0)
  have := tendstoInMeasure_comp_continuousAt (tendstoInMeasure_prodMk h0 h1) hq
  have ha1 : linAutocov σ2 (fun j => a ^ j) 1 / linAutocov σ2 (fun j => a ^ j) 0 = a := by
    have h := ar1_acf hσ ha 1
    simpa [acf] using h
  simpa only [ha1] using this

/-- The sample autocovariance `γ̂ₙ(h) = (1/n) Σ_{t < n} x_t x_{t+h}` (uncentred). -/
noncomputable def sampleAutocov (x : ℤ → Ω → ℝ) (n h : ℕ) (ω : Ω) : ℝ :=
  1 / n * ∑ t ∈ range n, x t ω * x ((t : ℤ) + h) ω

open WhiteNoise in
/-- **A lone Rademacher coordinate has mean zero against any function of the others.** -/
theorem integral_rad_mul_eq_zero (s : ℤ) (S : Finset ℤ) (hs : s ∉ S) (F : (S → Bool) → ℝ) :
    ∫ ω, rad s ω * F (fun i : S => ω i) ∂(coins ℤ) = 0 := by
  have hind : iIndepFun (fun k (ω : ℤ → Bool) => ω k) (coins ℤ) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_pi_apply k)]
    simp only [coins, Measure.infinitePi_map_eval]
    exact Measure.map_id
  have hST : Disjoint ({s} : Finset ℤ) S := Finset.disjoint_singleton_left.mpr hs
  have hI := (hind.indepFun_finset {s} S hST fun k => measurable_pi_apply k).comp
    (φ := fun y : ({s} : Finset ℤ) → Bool => sgn (y ⟨s, Finset.mem_singleton_self s⟩))
    (ψ := F) (measurable_of_countable _) (measurable_of_countable _)
  have := hI.integral_mul_eq_mul_integral
    ((measurable_of_countable _).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      ).aestronglyMeasurable
    ((measurable_of_countable F).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      ).aestronglyMeasurable
  simp only [Function.comp_def] at this
  change ∫ ω, sgn (ω s) * F (fun i : S => ω i) ∂(coins ℤ) = 0
  rw [show (∫ ω, sgn (ω s) * F (fun i : S => ω i) ∂(coins ℤ))
      = ∫ x, ((fun x : ℤ → Bool => sgn (x s)) * fun x : ℤ → Bool => F fun i : S => x i) x
          ∂(coins ℤ)
      from rfl, this]
  have h0 : ∫ ω, sgn (ω s) ∂(coins ℤ) = 0 := integral_rad s
  rw [h0, zero_mul]

open WhiteNoise in
lemma abs_rad_le (i : ℤ) (ω : ℤ → Bool) : |rad i ω| ≤ 1 := by
  simp only [rad, sgn]; split_ifs <;> norm_num

open WhiteNoise in
/-- `E[r_s r_{s+1} r_t r_{t+1}] = [s = t]` for Rademacher noise. -/
theorem integral_rad_four (s t : ℤ) :
    ∫ ω, rad s ω * rad (s + 1) ω * (rad t ω * rad (t + 1) ω) ∂(coins ℤ)
      = if s = t then 1 else 0 := by
  -- the lone-coordinate case `s < t`
  have key : ∀ s t : ℤ, s < t →
      ∫ ω, rad s ω * rad (s + 1) ω * (rad t ω * rad (t + 1) ω) ∂(coins ℤ) = 0 := by
    intro s t hst
    set S : Finset ℤ := {s + 1, t, t + 1}
    have hs : s ∉ S := by simp only [S, Finset.mem_insert, Finset.mem_singleton]; omega
    have h := integral_rad_mul_eq_zero s S hs
      (fun y => sgn (y ⟨s + 1, by simp [S]⟩) * sgn (y ⟨t, by simp [S]⟩) *
        sgn (y ⟨t + 1, by simp [S]⟩))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [rad]; ring
  split_ifs with e
  · subst e
    have : ∀ ω, rad s ω * rad (s + 1) ω * (rad s ω * rad (s + 1) ω) = 1 := fun ω => by
      have h1 := rad_mul_self s ω
      have h2 := rad_mul_self (s + 1) ω
      linear_combination rad (s + 1) ω * rad (s + 1) ω * h1 + h2
    simp [this]
  · rcases lt_or_gt_of_ne e with h | h
    · exact key s t h
    · rw [← key t s h]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

open WhiteNoise in
/-- **Rademacher white noise**: `γ̂ₙ(0) = 1` for `n ≥ 1`. -/
theorem rad_sampleAutocov_zero {n : ℕ} (hn : 1 ≤ n) (ω : ℤ → Bool) :
    sampleAutocov (fun t => rad t) n 0 ω = 1 := by
  unfold sampleAutocov
  simp only [Nat.cast_zero, add_zero, rad_mul_self, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

open WhiteNoise in
/-- **Rademacher white noise**: `E[γ̂ₙ(1)²] = 1/n`, so `γ̂ₙ(1) →p 0`. -/
theorem rad_sampleAutocov_one :
    (∀ n : ℕ, 1 ≤ n →
      ∫ ω, sampleAutocov (fun t => rad t) n 1 ω ^ 2 ∂(coins ℤ) = 1 / n) ∧
    TendstoInMeasure (coins ℤ) (fun n ω => sampleAutocov (fun t => rad t) n 1 ω) atTop
      (fun _ => 0) := by
  have hmeas : ∀ i : ℤ, Measurable (rad i) := measurable_rad
  have hint4 : ∀ s t : ℤ, Integrable
      (fun ω => rad s ω * rad (s + 1) ω * (rad t ω * rad (t + 1) ω)) (coins ℤ) := fun s t =>
    Integrable.of_bound
      ((((hmeas s).mul (hmeas (s + 1))).mul ((hmeas t).mul (hmeas (t + 1)))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have := abs_rad_le s ω; have := abs_rad_le (s + 1) ω
        have := abs_rad_le t ω; have := abs_rad_le (t + 1) ω
        have := abs_nonneg (rad s ω); have := abs_nonneg (rad (s + 1) ω)
        have := abs_nonneg (rad t ω); have := abs_nonneg (rad (t + 1) ω)
        calc |rad s ω| * |rad (s + 1) ω| * (|rad t ω| * |rad (t + 1) ω|) ≤ 1 * 1 * (1 * 1) := by
              gcongr
          _ = 1 := by norm_num)
  have hsq : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, sampleAutocov (fun t => rad t) n 1 ω ^ 2 ∂(coins ℤ) = 1 / n := by
    intro n hn
    have hexp : (fun ω => sampleAutocov (fun t => rad t) n 1 ω ^ 2)
        = fun ω => 1 / (n : ℝ) ^ 2 * ∑ s ∈ range n, ∑ t ∈ range n,
          rad (s : ℤ) ω * rad ((s : ℤ) + 1) ω * (rad (t : ℤ) ω * rad ((t : ℤ) + 1) ω) := by
      funext ω
      simp only [sampleAutocov, Nat.cast_one]
      rw [mul_pow, sq (∑ t ∈ range n, _), Finset.sum_mul_sum]
      ring
    rw [hexp, integral_const_mul, integral_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun t _ => hint4 _ _]
    simp_rw [integral_finsetSum _ fun t _ => hint4 _ _, integral_rad_four]
    simp only [Nat.cast_inj, Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_boole]
    simp only [Finset.filter_true_of_mem fun x hx => Finset.mem_range.mp hx, Finset.card_range]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨hsq, ?_⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hfin : ∀ n : ℕ, 1 ≤ n → (coins ℤ) {ω | ε ≤ dist (sampleAutocov (fun t => rad t) n 1 ω) 0}
      ≤ ENNReal.ofReal (1 / (n * ε ^ 2)) := by
    intro n hn
    have hmeasS : Measurable (sampleAutocov (fun t => rad t) n 1) := by
      unfold sampleAutocov
      exact measurable_const.mul (Finset.measurable_sum _ fun t _ =>
        (hmeas _).mul (hmeas _))
    have hintS : Integrable (fun ω => sampleAutocov (fun t => rad t) n 1 ω ^ 2) (coins ℤ) := by
      by_contra hni
      have := integral_undef hni
      rw [hsq n hn] at this
      have : (0 : ℝ) < 1 / n := by positivity
      linarith
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      hintS (ε ^ 2)
    rw [hsq n hn] at hm
    have hset : {ω | ε ≤ dist (sampleAutocov (fun t => rad t) n 1 ω) 0}
        = {ω | ε ^ 2 ≤ sampleAutocov (fun t => rad t) n 1 ω ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
      rw [← sq_abs (sampleAutocov _ n 1 ω)]
      exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm
    rw [hset, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    have : (n : ℝ) ≠ 0 := by positivity
    calc (coins ℤ).real {ω | ε ^ 2 ≤ sampleAutocov (fun t => rad t) n 1 ω ^ 2} * ((n : ℝ) * ε ^ 2)
        = (n : ℝ) * (ε ^ 2 *
            (coins ℤ).real {ω | ε ^ 2 ≤ sampleAutocov (fun t => rad t) n 1 ω ^ 2}) := by
          ring
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) := by gcongr
      _ = 1 := by field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n * ε ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_atTop_nhds_zero_nat).div_const (ε ^ 2)
    simp only [zero_div] at this
    refine this.congr fun n => ?_
    rw [div_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hfin n hn

open WhiteNoise in
/-- **Non-vacuity: Yule–Walker on Rademacher white noise.** `x_t = r_t` is the AR(1) with
`a = 0` (pathwise recursion and autocovariance `linAutocov 1 0ʲ`), its sample autocovariances
satisfy the hypotheses of `ar1_yw_consistent`, and the Yule–Walker estimator
`γ̂ₙ(1)/γ̂ₙ(0)` computed from the data converges in probability to `a = 0`. -/
theorem rad_yw_witness :
    IsAR (p := 0) (fun _ => (0 : ℝ)) (fun t => rad t) (fun t => rad t) ∧
    Autocov (coins ℤ) (fun t => rad t) (linAutocov 1 fun j => (0 : ℝ) ^ j) ∧
    TendstoInMeasure (coins ℤ) (fun n ω => sampleAutocov (fun t => rad t) n 0 ω) atTop
      (fun _ => linAutocov 1 (fun j => (0 : ℝ) ^ j) 0) ∧
    TendstoInMeasure (coins ℤ) (fun n ω => sampleAutocov (fun t => rad t) n 1 ω) atTop
      (fun _ => linAutocov 1 (fun j => (0 : ℝ) ^ j) 1) ∧
    TendstoInMeasure (coins ℤ)
      (fun n ω => sampleAutocov (fun t => rad t) n 1 ω / sampleAutocov (fun t => rad t) n 0 ω)
      atTop (fun _ => 0) := by
  have hγ : ∀ h : ℤ, linAutocov 1 (fun j => (0 : ℝ) ^ j) h = if h = 0 then 1 else 0 := by
    intro h
    have e := ar1_linAutocov 1 (a := 0) (by norm_num) h
    rw [e]
    by_cases h0 : h = 0
    · rw [h0]; norm_num
    · have : h.natAbs ≠ 0 := by omega
      rw [zero_pow this]; simp only [h0, ↓reduceIte]; norm_num
  have hT0 : TendstoInMeasure (coins ℤ) (fun n ω => sampleAutocov (fun t => rad t) n 0 ω)
      atTop (fun _ => linAutocov 1 (fun j => (0 : ℝ) ^ j) 0) := by
    rw [hγ]; simp only [↓reduceIte]
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    have : {ω | ε ≤ dist (sampleAutocov (fun t => rad t) n 0 ω) 1} = ∅ := by
      ext ω; simp [rad_sampleAutocov_zero hn ω, not_le.mpr hε]
    rw [this, measure_empty]
  have hT1 : TendstoInMeasure (coins ℤ) (fun n ω => sampleAutocov (fun t => rad t) n 1 ω)
      atTop (fun _ => linAutocov 1 (fun j => (0 : ℝ) ^ j) 1) := by
    rw [hγ]; exact rad_sampleAutocov_one.2
  have hYW := ar1_yw_consistent (P := coins ℤ) (σ2 := 1) one_ne_zero (a := 0) (by norm_num)
    (γhat := fun n ω h => sampleAutocov (fun t => rad t) n h.natAbs ω) hT0 hT1
  refine ⟨fun t ω => by simp only [zero_mul, Finset.sum_const_zero, zero_add], fun t s => ?_,
    hT0, hT1, hYW⟩
  rw [integral_rad_mul, hγ]
  simp only [sub_eq_zero]

end Econ.TimeSeries.MA
