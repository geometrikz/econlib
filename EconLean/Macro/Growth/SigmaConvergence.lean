/-
# β-convergence versus σ-convergence

Barro and Sala-i-Martin (1992), "Convergence", JPE 100(2), and *Economic
Growth*, §11.1; Quah (1993), "Galton's Fallacy and Tests of the
Convergence Hypothesis", Scand. J. Econ.; Friedman (1992).

**Setting.** A cross-section of economies is a probability space `Ω`
(for example a finite sample with the empirical measure). Log income
evolves as `Y' = c + (1 − b) Y + ε` with convergence speed `b ∈ (0, 1)`
(monotone convergence; `ρ = 1 − b`, and the results only need `ρ² < 1`)
and a shock `ε` uncorrelated with `Y` (`cov[Y, ε] = 0`; independence
implies this via `IndepFun.covariance_eq_zero`), both square integrable.
Dispersion is measured by the variance of log income (σ² rather than σ;
equivalent for the inequalities).

**Results.**
* `beta_convergence`: `cov(Y' − Y, Y) = −b Var Y`, and `ols_slope`: when
  `Var Y > 0` the cross-section regression of growth on initial income
  has slope `−b` (β-convergence: poor economies grow faster).
* `var_law`: `Var Y' = ρ² Var Y + Var ε`.
* `sigma_falls_iff`: dispersion falls (σ-convergence) iff
  `Var Y > σ*² = Var ε/(1 − ρ²)`.
* `galton_stationary` (Quah, Friedman): at `Var Y = σ*² > 0` the slope is
  `−b < 0` while dispersion is constant: β-convergence with no
  σ-convergence (Galton's fallacy).
* `beta_without_sigma`: with dispersion below `σ*²`, the slope is `−b`
  yet dispersion rises.
* For a process `Y_t` (`IsProcess`): `tendsto_var`, dispersion converges
  to `σ*²` from any initial cross-section; `isProcess_const` shows the
  structure is satisfiable.

**Deviations.** Discrete time with a one-period growth regression
(Barro–Sala-i-Martin regress `(1/T) log(y_T/y_0)`, coefficient
`−(1 − e^{−βT})/T`); common convergence speed and intercept, so no
conditional convergence (heterogeneous intercepts correlated with `Y`
would break the covariance identity); shocks with common variance.
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace SigmaConvergence

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Next-period log income. -/
def next (c b : ℝ) (Y ε : Ω → ℝ) : Ω → ℝ := fun ω => c + (1 - b) * Y ω + ε ω

/-- Long-run dispersion `σ*² = s²/(1 − ρ²)`. -/
def sigmaStar (b s2 : ℝ) : ℝ := s2 / (1 - (1 - b) ^ 2)

omit [MeasurableSpace Ω] in
theorem next_eq (c b : ℝ) (Y ε : Ω → ℝ) :
    next c b Y ε = fun ω => c + ((1 - b) • Y + ε) ω := by
  funext ω; simp [next, add_assoc]

/-- **Variance law** `Var Y' = ρ² Var Y + Var ε`. -/
theorem var_law {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ)
    (hcov : cov[Y, ε; μ] = 0) :
    Var[next c b Y ε; μ] = (1 - b) ^ 2 * Var[Y; μ] + Var[ε; μ] := by
  have hYs : MemLp ((1 - b) • Y) 2 μ := hY.const_smul _
  rw [next_eq, variance_const_add (hYs.add hε).aestronglyMeasurable,
    variance_add hYs hε, variance_smul, covariance_smul_left, hcov]
  ring

/-- The variance law under independence. -/
theorem var_law_of_indep {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ)
    (hind : Y ⟂ᵢ[μ] ε) :
    Var[next c b Y ε; μ] = (1 - b) ^ 2 * Var[Y; μ] + Var[ε; μ] :=
  var_law hY hε (hind.covariance_eq_zero hY hε)

/-- **β-convergence**: `cov(Y' − Y, Y) = −b Var Y`. -/
theorem beta_convergence {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ)
    (hcov : cov[Y, ε; μ] = 0) :
    cov[fun ω => next c b Y ε ω - Y ω, Y; μ] = -b * Var[Y; μ] := by
  have hYs : MemLp ((-b) • Y) 2 μ := hY.const_smul _
  have e : (fun ω => next c b Y ε ω - Y ω) = fun ω => c + ((-b) • Y + ε) ω := by
    funext ω; simp [next]; ring
  rw [e, covariance_const_add_left ((hYs.add hε).integrable one_le_two),
    covariance_add_left hYs hε hY, covariance_smul_left,
    covariance_self hY.aemeasurable, covariance_comm, hcov, add_zero]

/-- **OLS slope** of growth on initial income is `−b`. -/
theorem ols_slope {c b : ℝ} {Y ε : Ω → ℝ} (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ)
    (hcov : cov[Y, ε; μ] = 0) (hV : 0 < Var[Y; μ]) :
    cov[fun ω => next c b Y ε ω - Y ω, Y; μ] / Var[Y; μ] = -b := by
  rw [beta_convergence hY hε hcov]; field_simp

/-- **σ-convergence criterion**: with `0 < b < 1`, dispersion falls iff it
exceeds `σ*²`. -/
theorem sigma_falls_iff {c b : ℝ} (hb : 0 < b) (hb1 : b < 1) {Y ε : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0) :
    Var[next c b Y ε; μ] < Var[Y; μ] ↔ sigmaStar b (Var[ε; μ]) < Var[Y; μ] := by
  rw [var_law hY hε hcov, sigmaStar]
  have hd : 0 < 1 - (1 - b) ^ 2 := by nlinarith
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- **Galton's fallacy, stationary case** (Quah 1993, Friedman 1992): at
the stationary dispersion `σ*² > 0` the growth regression has slope
`−b < 0`, yet dispersion is unchanged. -/
theorem galton_stationary {c b : ℝ} (hb : 0 < b) (hb1 : b < 1) {Y ε : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0)
    (hstat : Var[Y; μ] = sigmaStar b (Var[ε; μ])) (hV : 0 < Var[Y; μ]) :
    cov[fun ω => next c b Y ε ω - Y ω, Y; μ] / Var[Y; μ] = -b ∧ -b < 0 ∧
      Var[next c b Y ε; μ] = Var[Y; μ] := by
  refine ⟨ols_slope hY hε hcov hV, by linarith, ?_⟩
  rw [var_law hY hε hcov]
  rw [sigmaStar] at hstat
  have hd : 0 < 1 - (1 - b) ^ 2 := by nlinarith
  rw [eq_div_iff hd.ne'] at hstat
  linarith

/-- **β without σ**: with positive initial dispersion below `σ*²`, the
growth regression has slope `−b < 0`, yet dispersion rises. -/
theorem beta_without_sigma {c b : ℝ} (hb : 0 < b) (hb1 : b < 1) {Y ε : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hε : MemLp ε 2 μ) (hcov : cov[Y, ε; μ] = 0) (hV : 0 < Var[Y; μ])
    (hlow : Var[Y; μ] < sigmaStar b (Var[ε; μ])) :
    cov[fun ω => next c b Y ε ω - Y ω, Y; μ] / Var[Y; μ] = -b ∧ -b < 0 ∧
      Var[Y; μ] < Var[next c b Y ε; μ] := by
  refine ⟨ols_slope hY hε hcov hV, by linarith, ?_⟩
  rw [var_law hY hε hcov]
  rw [sigmaStar] at hlow
  have hd : 0 < 1 - (1 - b) ^ 2 := by nlinarith
  rw [lt_div_iff₀ hd] at hlow
  linarith

/-- A cross-section process with a common shock variance `s2`. -/
structure IsProcess (c b s2 : ℝ) (Y ε : ℕ → Ω → ℝ) : Prop where
  memY : ∀ t, MemLp (Y t) 2 μ
  memε : ∀ t, MemLp (ε t) 2 μ
  uncorr : ∀ t, cov[Y t, ε (t + 1); μ] = 0
  law : ∀ t, Y (t + 1) = next c b (Y t) (ε (t + 1))
  var : ∀ t, Var[ε (t + 1); μ] = s2

/-- **Dispersion converges** to `σ*²` from any initial cross-section. -/
theorem tendsto_var {c b s2 : ℝ} (hb : 0 < b) (hb1 : b < 1) {Y ε : ℕ → Ω → ℝ}
    (h : IsProcess (μ := μ) c b s2 Y ε) :
    Tendsto (fun t => Var[Y t; μ]) atTop (𝓝 (sigmaStar b s2)) := by
  set ρ2 := (1 - b) ^ 2 with hρ
  have h0 : 0 ≤ ρ2 := sq_nonneg _
  have h1 : ρ2 < 1 := by rw [hρ]; nlinarith
  have hd : 1 - ρ2 ≠ 0 := by linarith
  have step : ∀ t, Var[Y (t + 1); μ] - sigmaStar b s2 = ρ2 * (Var[Y t; μ] - sigmaStar b s2) := by
    intro t
    rw [h.law t, var_law (h.memY t) (h.memε (t + 1)) (h.uncorr t), h.var t, sigmaStar, ← hρ]
    field_simp
    ring
  have closed : ∀ t, Var[Y t; μ] - sigmaStar b s2 = ρ2 ^ t * (Var[Y 0; μ] - sigmaStar b s2) := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [step n, ih, pow_succ]; ring
  have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const
    (Var[Y 0; μ] - sigmaStar b s2)).add_const (sigmaStar b s2)
  rw [zero_mul, zero_add] at hp
  refine hp.congr fun t => ?_
  linarith [closed t]

/-- `IsProcess` is satisfiable. This witness is degenerate (no shocks, zero
dispersion); non-degenerate witnesses exist on small finite spaces but are
not constructed here. -/
theorem isProcess_const (b : ℝ) :
    IsProcess (μ := μ) 0 b 0 (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) where
  memY _ := memLp_const 0
  memε _ := memLp_const 0
  uncorr _ := by simp [covariance]
  law _ := by funext ω; simp [next]
  var _ := variance_zero μ

end SigmaConvergence
end Econ

end
