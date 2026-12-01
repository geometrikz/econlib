/-
# Autocovariances of a linear process (MA(∞))

Hamilton, *Time Series Analysis* (1994), §3.3 (eq. 3.3.17–3.3.18), §3.4 (eq. 3.4.5–3.4.8) and
§3.5 (ARMA(1, 1); cf. the γ(0) formula there); Brockwell and Davis (1991), Prop. 3.1.1 and §3.3.

**The model.** `ε` is white noise with variance `σ²` (`IsWhiteNoise`) that is moreover uniformly
bounded, `|ε_t(ω)| ≤ K` (as in `ARMA.lean`/`PsiWeights.lean`, where the causal representation is
pathwise for bounded noise), on a finite (e.g. probability) measure space. For absolutely summable weights `ψ`, the
linear process is `x_t = Σⱼ ψⱼ ε_{t−j}` (`linProc`, a pathwise absolutely convergent series).

**The results.**

* `linProc_autocov` : **`E[x_t x_s] = γ(t − s)` with `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}`**
  (`linAutocov`), proved by truncating to the MA(N) of `MAAutocov.lean` and passing to the limit
  by dominated convergence (for the expectation and for the series of products).
* `linProc_mean` : `E[x_t] = 0`, so these are the autocovariances.
* `ar1_linAutocov` : for `ψⱼ = aʲ`, `|a| < 1`: `γ(h) = σ² a^{|h|} / (1 − a²)`.
* `arma11_psiW_closed`, `arma11_psiW_autocov_zero` : the same in terms of `psiW`.
* `arma11_linAutocov_zero` : for the ARMA(1, 1) weights `ψ₀ = 1`, `ψ_{j+1} = aʲ(a + b)`:
  `γ(0) = σ² (1 + 2ab + b²) / (1 − a²)`.
* `ar1_causal_witness` : with Rademacher white noise, the causal AR(1) solution
  `x_t = Σⱼ (1/2)ʲ ε_{t−j}` solves `x_t = x_{t−1}/2 + ε_t` pathwise and is stationary with
  `γ(h) = (4/3)(1/2)^{|h|}`, so `γ(1) = γ(0)/2` (the AR(1) Yule–Walker relation, checked
  numerically; `Innovation` is not derived here).

**Scope.** Noise bounded at every `t` and `ω` (this excludes Gaussian noise), one-sided
absolutely summable weights (Hamilton's L² theory needs only square summability), and a finite
measure; the general mean-square theory of `Σ ψⱼ ε_{t−j}` is not formalised here. Only `γ(0)` is
given here for ARMA(1, 1); `γ(h)` for `h ≥ 1` is in `ARMAAutocov.lean`.
-/
module

public import EconLean.Econometrics.TimeSeries.MAAutocov
public import EconLean.Econometrics.TimeSeries.PsiWeights
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Filter Topology Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The linear process `x_t = Σⱼ ψⱼ ε_{t−j}`. -/
noncomputable def linProc (ψ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, ψ j * ε (t - j) ω

/-- Its autocovariance `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}`. -/
noncomputable def linAutocov (σ2 : ℝ) (ψ : ℕ → ℝ) (h : ℤ) : ℝ :=
  σ2 * ∑' j : ℕ, ψ j * ψ (j + h.natAbs)

/-- The truncation `ψᴺ = ψ · 1[j ≤ N]`. -/
def truncW (ψ : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := fun j => if j ≤ N then ψ j else 0

lemma truncW_vanish (ψ : ℕ → ℝ) (N : ℕ) : ∀ j, N < j → truncW ψ N j = 0 := fun j hj => by
  simp only [truncW, show ¬ j ≤ N by omega, ↓reduceIte]

omit [MeasurableSpace Ω] in
lemma maProc_truncW (ψ : ℕ → ℝ) (N : ℕ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    maProc (truncW ψ N) N ε t ω = ∑ j ∈ range (N + 1), ψ j * ε (t - j) ω := by
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [truncW, show j ≤ N by omega, ↓reduceIte]

omit [MeasurableSpace Ω] in
lemma summable_lin {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) {ε : ℤ → Ω → ℝ} {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) (t : ℤ) (ω : Ω) : Summable fun j : ℕ => ψ j * ε (t - j) ω :=
  Summable.of_norm_bounded (hψ.mul_right K) fun j => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _ _) (abs_nonneg _)

omit [MeasurableSpace Ω] in
/-- Pointwise convergence of the truncations. -/
lemma tendsto_maProc_truncW {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) {ε : ℤ → Ω → ℝ} {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) (t : ℤ) (ω : Ω) :
    Tendsto (fun N => maProc (truncW ψ N) N ε t ω) atTop (𝓝 (linProc ψ ε t ω)) := by
  simp_rw [maProc_truncW]
  exact ((summable_lin hψ hK t ω).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

omit [MeasurableSpace Ω] in
/-- Uniform bound on the truncations: `|xᴺ_t| ≤ K Σ|ψ|`. -/
lemma abs_maProc_truncW_le {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) {ε : ℤ → Ω → ℝ} {K : ℝ}
    (hK : ∀ t ω, |ε t ω| ≤ K) (N : ℕ) (t : ℤ) (ω : Ω) :
    |maProc (truncW ψ N) N ε t ω| ≤ (∑' j, |ψ j|) * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ω)
  rw [maProc_truncW]
  calc |∑ j ∈ range (N + 1), ψ j * ε (t - j) ω|
      ≤ ∑ j ∈ range (N + 1), |ψ j| * K := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hK _ _) (abs_nonneg _)
    _ = (∑ j ∈ range (N + 1), |ψ j|) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' j, |ψ j|) * K :=
        mul_le_mul_of_nonneg_right (hψ.sum_le_tsum _ fun _ _ => abs_nonneg _) hK0

lemma aestronglyMeasurable_maProc {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2)
    (θ : ℕ → ℝ) (q : ℕ) (t : ℤ) : AEStronglyMeasurable (maProc θ q ε t) μ := by
  have : maProc θ q ε t = ∑ j ∈ range (q + 1), fun ω => θ j * ε (t - j) ω := by
    funext ω; simp [maProc]
  rw [this]
  exact Finset.aestronglyMeasurable_sum _ fun j _ => (hε.1 _).aestronglyMeasurable.const_mul _

/-- The truncated autocovariances converge: `Σⱼ ψᴺⱼ ψᴺ_{j+n} → Σⱼ ψⱼ ψ_{j+n}`. -/
lemma tendsto_truncW_autocov {ψ : ℕ → ℝ} (hψ : Summable fun j => |ψ j|) (n : ℕ) :
    Tendsto (fun N => ∑ j ∈ range (N + 1), truncW ψ N j * truncW ψ N (j + n)) atTop
      (𝓝 (∑' j, ψ j * ψ (j + n))) := by
  have hfin : ∀ N, ∑ j ∈ range (N + 1), truncW ψ N j * truncW ψ N (j + n)
      = ∑' j, truncW ψ N j * truncW ψ N (j + n) := fun N => by
    refine (tsum_eq_sum fun j hj => ?_).symm
    simp only [Finset.mem_range, not_lt] at hj
    rw [truncW_vanish ψ N j (by omega), zero_mul]
  simp_rw [hfin]
  set B := ∑' j, |ψ j|
  have hB : ∀ j, |ψ j| ≤ B := fun j => by
    simpa using hψ.sum_le_tsum {j} fun _ _ => abs_nonneg _
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => |ψ j| * B) (hψ.mul_right B)
    (fun j => ?_) (Eventually.of_forall fun N j => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (j + n)] with N hN
    simp only [truncW, show j ≤ N by omega, show j + n ≤ N by omega, ↓reduceIte]
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _)
    · simp only [truncW]; split_ifs <;> simp
    · simp only [truncW]; split_ifs
      · exact hB _
      · simpa using (abs_nonneg _).trans (hB 0)

/-- **Autocovariances of a linear process** for `s = t + n`. -/
theorem linProc_integral_mul [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) (t : ℤ) (n : ℕ) :
    ∫ ω, linProc ψ ε t ω * linProc ψ ε (t + n) ω ∂μ = σ2 * ∑' j, ψ j * ψ (j + n) := by
  set M := (∑' j, |ψ j|) * K
  have hlim : Tendsto (fun N => ∫ ω, maProc (truncW ψ N) N ε t ω *
      maProc (truncW ψ N) N ε (t + n) ω ∂μ) atTop
      (𝓝 (∫ ω, linProc ψ ε t ω * linProc ψ ε (t + n) ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M * M) (fun N => ?_)
      (integrable_const _) (fun N => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · exact (aestronglyMeasurable_maProc hε _ _ _).mul (aestronglyMeasurable_maProc hε _ _ _)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_maProc_truncW_le hψ hK N t ω) (abs_maProc_truncW_le hψ hK N _ ω)
        (abs_nonneg _) ((abs_nonneg _).trans (abs_maProc_truncW_le hψ hK N t ω))
    · exact (tendsto_maProc_truncW hψ hK t ω).mul (tendsto_maProc_truncW hψ hK _ ω)
  have hval : ∀ N, ∫ ω, maProc (truncW ψ N) N ε t ω * maProc (truncW ψ N) N ε (t + n) ω ∂μ
      = σ2 * ∑ j ∈ range (N + 1), truncW ψ N j * truncW ψ N (j + n) := fun N => by
    rw [ma_integral_mul hε, double_sum_collapse _ (truncW_vanish ψ N)]
  simp_rw [hval] at hlim
  exact tendsto_nhds_unique hlim ((tendsto_truncW_autocov hψ n).const_mul σ2)

/-- **Stationarity of a linear process**: `E[x_t x_s] = σ² Σⱼ ψⱼ ψ_{j+|t−s|}`. -/
theorem linProc_autocov [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) :
    Autocov μ (linProc ψ ε) (linAutocov σ2 ψ) := by
  intro t s
  rcases le_total t s with hts | hts
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, s = t + n := ⟨(s - t).toNat, by omega⟩
    subst hn
    rw [linProc_integral_mul hε hK hψ, linAutocov, show t - (t + (n : ℤ)) = -(n : ℤ) by ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
    subst hn
    rw [integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _),
      linProc_integral_mul hε hK hψ, linAutocov, show s + (n : ℤ) - s = (n : ℤ) by ring,
      Int.natAbs_natCast]

/-- **Mean zero.** -/
theorem linProc_mean [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) (t : ℤ) : ∫ ω, linProc ψ ε t ω ∂μ = 0 := by
  have hlim : Tendsto (fun N => ∫ ω, maProc (truncW ψ N) N ε t ω ∂μ) atTop
      (𝓝 (∫ ω, linProc ψ ε t ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (∑' j, |ψ j|) * K)
      (fun N => aestronglyMeasurable_maProc hε _ _ _) (integrable_const _)
      (fun N => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_maProc_truncW_le hψ hK N t ω)
      (Eventually.of_forall fun ω => tendsto_maProc_truncW hψ hK t ω)
  simp_rw [ma_mean hε] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **AR(1)**: `ψⱼ = aʲ` gives `γ(h) = σ² a^{|h|} / (1 − a²)`. -/
theorem ar1_linAutocov (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (h : ℤ) :
    linAutocov σ2 (fun j => a ^ j) h = σ2 * (a ^ h.natAbs / (1 - a ^ 2)) := by
  unfold linAutocov
  have ha2 : |a ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg a]
  have hrw : (fun j : ℕ => a ^ j * a ^ (j + h.natAbs)) = fun j => a ^ h.natAbs * (a ^ 2) ^ j := by
    funext j; ring
  rw [hrw, tsum_mul_left, tsum_geometric_of_abs_lt_one ha2]
  ring

/-- **ARMA(1, 1) variance**: `ψ₀ = 1`, `ψ_{j+1} = aʲ(a + b)` gives
`γ(0) = σ² (1 + 2ab + b²) / (1 − a²)`. -/
theorem arma11_linAutocov_zero (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) 0
      = σ2 * ((1 + 2 * a * b + b ^ 2) / (1 - a ^ 2)) := by
  unfold linAutocov
  have ha2 : |a ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg a]
  have h1 : 1 - a ^ 2 ≠ 0 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    linarith
  have hs : Summable fun j : ℕ => (a + b) ^ 2 * (a ^ 2) ^ j :=
    (summable_geometric_of_abs_lt_one ha2).mul_left _
  have hsum : Summable fun j : ℕ =>
      (if j = 0 then (1 : ℝ) else a ^ (j - 1) * (a + b)) *
        (if j + (0 : ℤ).natAbs = 0 then 1 else a ^ (j + (0 : ℤ).natAbs - 1) * (a + b)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine hs.congr fun j => ?_
    simp only [Int.natAbs_zero, add_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [hsum.tsum_eq_zero_add]
  have : ∀ j : ℕ, (if j + 1 = 0 then (1 : ℝ) else a ^ (j + 1 - 1) * (a + b)) *
      (if j + 1 + (0 : ℤ).natAbs = 0 then 1 else a ^ (j + 1 + (0 : ℤ).natAbs - 1) * (a + b))
      = (a + b) ^ 2 * (a ^ 2) ^ j := fun j => by
    simp only [Int.natAbs_zero, add_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one ha2]
  simp only [Int.natAbs_zero, add_zero, ↓reduceIte, mul_one]
  field_simp
  ring

/-- The closed form above is the ψ-recursion's ARMA(1, 1) solution `psiW` (`psiW_arma11`). -/
theorem arma11_psiW_closed (a b : ℝ) :
    ARMA.psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else if j = 1 then b else 0)
      = fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b) := by
  funext j
  cases j with
  | zero => simpa using (ARMA.psiW_arma11 a b).1
  | succ j => simpa using (ARMA.psiW_arma11 a b).2 j

/-- **ARMA(1, 1) variance in terms of `psiW`.** -/
theorem arma11_psiW_autocov_zero (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    linAutocov σ2 (ARMA.psiW (p := 0) (fun _ => a)
      (fun j => if j = 0 then 1 else if j = 1 then b else 0)) 0
      = σ2 * ((1 + 2 * a * b + b ^ 2) / (1 - a ^ 2)) := by
  rw [arma11_psiW_closed, arma11_linAutocov_zero σ2 ha b]

/-- **Non-vacuity: the causal AR(1) with Rademacher noise.** On `coins ℤ`, with
`ε_t = r_t` (white noise, `σ² = 1`, `|ε| ≤ 1`), the series `x_t = Σⱼ (1/2)ʲ ε_{t−j}` solves the
AR(1) recursion `x_t = x_{t−1}/2 + ε_t` pathwise, has mean zero, and is stationary with
`γ(h) = (4/3)(1/2)^{|h|}`. -/
theorem ar1_causal_witness :
    IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 ∧
    (∀ (t : ℤ) (ω : ℤ → Bool), |WhiteNoise.rad t ω| ≤ 1) ∧
    IsAR (p := 0) (fun _ => (1 / 2 : ℝ)) (linProc (fun j => (1 / 2 : ℝ) ^ j)
      (fun t => WhiteNoise.rad t)) (fun t => WhiteNoise.rad t) ∧
    (∀ t, ∫ ω, linProc (fun j => (1 / 2 : ℝ) ^ j) (fun t => WhiteNoise.rad t) t ω
      ∂(WhiteNoise.coins ℤ) = 0) ∧
    Autocov (WhiteNoise.coins ℤ) (linProc (fun j => (1 / 2 : ℝ) ^ j) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j)) ∧
    (∀ h : ℤ, linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) h = 4 / 3 * (1 / 2) ^ h.natAbs) ∧
    linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) 1 = 1 / 2 * linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) 0 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  have hψ : Summable fun j => |(1 / 2 : ℝ) ^ j| := by
    simp_rw [abs_pow]
    exact summable_geometric_of_lt_one (abs_nonneg _) (by norm_num)
  have hγ : ∀ h : ℤ, linAutocov 1 (fun j => (1 / 2 : ℝ) ^ j) h = 4 / 3 * (1 / 2) ^ h.natAbs :=
    fun h => by rw [ar1_linAutocov 1 (by norm_num)]; norm_num; ring
  refine ⟨hwn, hK, fun t ω => ?_, linProc_mean hwn hK hψ, linProc_autocov hwn hK hψ, hγ,
    by rw [hγ, hγ]; norm_num⟩
  · have hpsi : (fun j => (1 / 2 : ℝ) ^ j)
        = ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ)) (fun j => if j = 0 then 1 else 0) := by
      funext j; rw [ARMA.psiW_ar1]
    have hb : ∀ t, |(fun t => WhiteNoise.rad t) t ω| ≤ 1 := fun t => hK t ω
    have := ARMA.psi_ma_isARMA (p := 0) (fun _ => (1 / 2 : ℝ)) (fun j => if j = 0 then 1 else 0)
      (by rw [← hpsi]; exact hψ) hb t
    have hw : ∑' j : ℕ, (if j = 0 then (1 : ℝ) else 0) * WhiteNoise.rad (t - j) ω
        = WhiteNoise.rad t ω := by
      rw [tsum_eq_single 0 fun j hj => by simp [hj]]
      simp
    simp only [hw, zero_add] at this
    simp only [linProc, hpsi]
    rw [this]

end Econ.TimeSeries.MA
