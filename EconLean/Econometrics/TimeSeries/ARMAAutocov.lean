/-
# Autocovariances of a causal ARMA process

Hamilton, *Time Series Analysis* (1994), §3.5 (ARMA(1, 1): `γ(0)`, `γ(1)`
and the recursion `γⱼ = φ γ_{j−1}` for `j ≥ 2`) and §3.6; Brockwell and Davis (1991), §3.3
(method 1: `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}`).

**The results.**

* `arma_causal_autocov` : under the root condition, with `θⱼ = 0` for `j > q` and bounded white
  noise `ε` on a finite measure space, the causal solution `x_t = Σⱼ ψⱼ ε_{t−j}` (`ψ = psiW φ θ`)
  **solves the ARMA(p+1, q) recursion pathwise, is in `L²` (`memLp_linProc`), has mean zero, and
  is second-moment stationary with `E[x_t x_s] = γ(t − s)`, `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}`** (these
  are covariances when `μ` is a probability measure).
* `arma11_linAutocov_succ` : for the ARMA(1, 1) `x_t = a x_{t−1} + ε_t + b ε_{t−1}`, `|a| < 1`:
  `γ(n+1) = σ² aⁿ (a + b)(1 + ab) / (1 − a²)`.
* `arma11_linAutocov_rec` : `γ(h) = a γ(h−1)` for `h ≥ 2` (the MA(1) part only affects `γ(0)`,
  `γ(1)`).
* `arma11_causal_witness` : with Rademacher noise (white noise, `σ² = 1`, `|ε| ≤ 1`), `a = 1/2` and
  any `b`, the causal ARMA(1, 1) solves the recursion, has mean zero, is stationary, and `γ(0) = (4/3)(1 + b + b²)`, `γ(1) = (4/3)(1/2 + b)(1 + b/2)`,
  `γ(2) = γ(1)/2`.

**Scope.** As in `LinearProcessAutocov.lean`: noise bounded at every `t` and `ω` (excludes
Gaussian noise); existence of the causal solution only (uniqueness among stationary solutions is
not stated).
-/
module

public import EconLean.Econometrics.TimeSeries.LinearProcessAutocov
public import EconLean.Econometrics.TimeSeries.PsiARMA

@[expose] public section

namespace Econ.TimeSeries.MA

open MeasureTheory Finset Econ.TimeSeries.YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

/-- A linear process with bounded noise and summable weights is bounded, hence in `L²`. -/
theorem memLp_linProc [IsFiniteMeasure μ] {ε : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) {ψ : ℕ → ℝ}
    (hψ : Summable fun j => |ψ j|) (t : ℤ) : MemLp (linProc ψ ε t) 2 μ := by
  have hm : AEStronglyMeasurable (linProc ψ ε t) μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N => aestronglyMeasurable_maProc hε (truncW ψ N) N t)
      (Filter.Eventually.of_forall fun ω => tendsto_maProc_truncW hψ hK t ω)
  refine MemLp.of_bound hm ((∑' j, |ψ j|) * K) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact le_of_tendsto' ((tendsto_maProc_truncW hψ hK t ω).abs)
    fun N => abs_maProc_truncW_le hψ hK N t ω

/-- **The causal ARMA(p+1, q) process is stationary with `γ(h) = σ² Σⱼ ψⱼ ψ_{j+|h|}`.** -/
theorem arma_causal_autocov [IsFiniteMeasure μ] {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, ARMA.lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    (θ : ℕ → ℝ) {q : ℕ} (hq : ∀ j, q < j → θ j = 0)
    {ε : ℤ → Ω → ℝ} {σ2 : ℝ} (hε : IsWhiteNoise μ ε σ2) {K : ℝ} (hK : ∀ t ω, |ε t ω| ≤ K) :
    (∀ ω, ARMA.IsARMA 0 φ (fun t => ∑' j : ℕ, θ j * ε (t - j) ω)
      (fun t => linProc (ARMA.psiW φ θ) ε t ω)) ∧
    (∀ t, MemLp (linProc (ARMA.psiW φ θ) ε t) 2 μ) ∧
    (∀ t, ∫ ω, linProc (ARMA.psiW φ θ) ε t ω ∂μ = 0) ∧
    Autocov μ (linProc (ARMA.psiW φ θ) ε) (linAutocov σ2 (ARMA.psiW φ θ)) := by
  have hψ := ARMA.summable_psiW_of_roots hroots θ hq
  exact ⟨fun ω => ARMA.arma_ma_isARMA_of_roots hroots θ hq (fun t => hK t ω),
    memLp_linProc hε hK hψ, linProc_mean hε hK hψ, linProc_autocov hε hK hψ⟩

/-- **ARMA(1, 1) autocovariances at lags `n + 1`**:
`γ(n+1) = σ² aⁿ (a + b)(1 + ab) / (1 − a²)`. -/
theorem arma11_linAutocov_succ (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) (n : ℕ) :
    linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ((n + 1 : ℕ) : ℤ)
      = σ2 * (a ^ n * ((a + b) * (1 + a * b)) / (1 - a ^ 2)) := by
  unfold linAutocov
  rw [Int.natAbs_natCast]
  have ha2 : |a ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg a]
  have h1 : 1 - a ^ 2 ≠ 0 := by
    have : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    linarith
  have hterm : ∀ j : ℕ, (if j + 1 = 0 then (1 : ℝ) else a ^ (j + 1 - 1) * (a + b)) *
      (if j + 1 + (n + 1) = 0 then 1 else a ^ (j + 1 + (n + 1) - 1) * (a + b))
      = ((a + b) ^ 2 * a ^ (n + 1)) * (a ^ 2) ^ j := fun j => by
    simp only [show j + 1 ≠ 0 by omega, show j + 1 + (n + 1) ≠ 0 by omega, ↓reduceIte,
      show j + 1 - 1 = j by omega, show j + 1 + (n + 1) - 1 = j + (n + 1) by omega]
    ring
  have hs : Summable fun j : ℕ =>
      (if j = 0 then (1 : ℝ) else a ^ (j - 1) * (a + b)) *
        (if j + (n + 1) = 0 then 1 else a ^ (j + (n + 1) - 1) * (a + b)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine ((summable_geometric_of_abs_lt_one ha2).mul_left ((a + b) ^ 2 * a ^ (n + 1))).congr
      fun j => ?_
    exact (hterm j).symm
  rw [hs.tsum_eq_zero_add]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one ha2]
  simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.zero_add, Nat.add_sub_cancel, one_mul]
  field_simp
  ring

/-- **ARMA(1, 1) recursion** `γ(h) = a γ(h − 1)` for `h ≥ 2`. -/
theorem arma11_linAutocov_rec (σ2 : ℝ) {a : ℝ} (ha : |a| < 1) (b : ℝ) (n : ℕ) :
    linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b)) ((n + 2 : ℕ) : ℤ)
      = a * linAutocov σ2 (fun j => if j = 0 then 1 else a ^ (j - 1) * (a + b))
        ((n + 1 : ℕ) : ℤ) := by
  rw [show n + 2 = (n + 1) + 1 by omega, arma11_linAutocov_succ σ2 ha b (n + 1),
    arma11_linAutocov_succ σ2 ha b n]
  ring

/-- **Non-vacuity: a causal ARMA(1, 1) with Rademacher noise.** For `a = 1/2` and any `b`, on
`coins ℤ` with `ε_t = r_t` (`σ² = 1`), `x_t = Σⱼ ψⱼ ε_{t−j}` solves
`x_t = x_{t−1}/2 + ε_t + b ε_{t−1}` pathwise, is stationary, and has
`γ(0) = (4/3)(1 + b + b²)`, `γ(1) = (4/3)(1/2 + b)(1 + b/2)`, `γ(2) = γ(1)/2`. -/
theorem arma11_causal_witness (b : ℝ) :
    IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 ∧
    (∀ (t : ℤ) (ω : ℤ → Bool), |WhiteNoise.rad t ω| ≤ 1) ∧
    (∀ ω, ARMA.IsARMA 0 (p := 0) (fun _ => (1 / 2 : ℝ))
      (fun t => ∑' j : ℕ, (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) *
        WhiteNoise.rad (t - j) ω)
      (fun t => linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) (fun t => WhiteNoise.rad t) t ω)) ∧
    (∀ t, ∫ ω, linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) (fun t => WhiteNoise.rad t) t ω
        ∂(WhiteNoise.coins ℤ) = 0) ∧
    Autocov (WhiteNoise.coins ℤ)
      (linProc (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) (fun t => WhiteNoise.rad t))
      (linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0))) ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) 0 = 4 / 3 * (1 + b + b ^ 2) ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) 1
      = 4 / 3 * ((1 / 2 + b) * (1 + b / 2)) ∧
    linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) 2
      = 1 / 2 * linAutocov 1 (ARMA.psiW (p := 0) (fun _ => (1 / 2 : ℝ))
        (fun j => if j = 0 then 1 else if j = 1 then b else 0)) 1 := by
  have hwn : IsWhiteNoise (WhiteNoise.coins ℤ) (fun t => WhiteNoise.rad t) 1 :=
    ⟨fun t => WhiteNoise.memLp_rad t 2, WhiteNoise.integral_rad,
      fun s t => WhiteNoise.integral_rad_mul s t⟩
  have hK : ∀ (t : ℤ) (ω : ℤ → Bool), |(fun t : ℤ => WhiteNoise.rad t) t ω| ≤ 1 := fun t ω => by
    simp only [WhiteNoise.rad, WhiteNoise.sgn]; split_ifs <;> norm_num
  have hq : ∀ j, 1 < j → (if j = 0 then (1 : ℝ) else if j = 1 then b else 0) = 0 := fun j hj => by
    simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  have h := arma_causal_autocov ARMA.psi_summable_witness.1 _ hq hwn hK
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have g1 := arma11_linAutocov_succ 1 ha b 0
  have g2 := arma11_linAutocov_succ 1 ha b 1
  have g0 := arma11_linAutocov_zero 1 ha b
  rw [← arma11_psiW_closed] at g0 g1 g2
  refine ⟨hwn, hK, h.1, h.2.2.1, h.2.2.2, ?_, ?_, ?_⟩
  · rw [g0]; norm_num; ring
  · have := g1; push_cast at this; rw [this]; norm_num; ring
  · have e1 := g1; have e2 := g2; push_cast at e1 e2
    rw [e2, e1]; ring

end Econ.TimeSeries.MA
