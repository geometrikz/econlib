/-
# The unemployment-volatility puzzle and the fundamental surplus

Shimer (2005), "The Cyclical Behavior of Equilibrium Unemployment and
Vacancies", AER, §III; Hagedorn and Manovskii (2008), AER; Hall (2005),
"Employment Fluctuations with Equilibrium Wage Stickiness", AER;
Ljungqvist and Sargent (2017), "The Fundamental Surplus", AER, §I–II.

**Setting.** The continuous-time DMP model of `Econ.DMP.Economy` with
Cobb–Douglas matching, interest rate `r ≥ 0` and worker bargaining power
`β ∈ [0, 1)`. The job-creation condition `jc(θ) = (1 − β)(y − b)` defines
equilibrium tightness `θ` as a strictly increasing function of productivity
`y`; equivalently, the **productivity locus** `y = b + jc(θ)/(1 − β)`
(`ylocus`, `isEquilibrium_iff`) is its inverse. The elasticity of
equilibrium tightness with respect to productivity is therefore
`ε = y / (θ · dy/dθ)` evaluated along the locus (`elasticity`; by the
inverse-function rule this is `(dθ/dy)(y/θ)`).

**Results.**
* `hasDerivAt_ylocus`, `jc'_pos`, `ylocus_strictMonoOn`: `dy/dθ = jc'(θ)/(1 − β) > 0`,
  so the locus is strictly increasing and `θ(y)` is well defined.
* `hasDerivAt_unemp`: along the Beveridge curve the elasticity of
  unemployment with respect to tightness is `−(1 − η)(1 − u)`, so the
  unemployment elasticity with respect to productivity is
  `−(1 − η)(1 − u) ε`.
* `elasticity_eq` (**fundamental-surplus decomposition**, Ljungqvist–
  Sargent): at an equilibrium,
  `ε = y/(y − b) · Υ` with `Υ = (r + s + βf(θ))/(η(r + s) + βf(θ))`, where
  `f(θ)` is the job-finding rate; `y − b` is the fundamental surplus.
* `one_lt_Υ`, `Υ_le`, `Υ_zero`: `1 < Υ ≤ 1/η` with equality at `β = 0`, so
  `elasticity_bounds`: `y/(y − b) < ε ≤ y/(η(y − b))`: only a small
  fundamental surplus can generate large volatility.
* Corollaries of the bounds: `shimer_puzzle`: with `b ≤ 0.4y` and
  `η ≥ 0.72` (Shimer's values) `ε < 2.5`; `shimer_calibrated`: at Shimer's
  quarterly calibration (`r = 0.012`, `s = 0.1`, `f = 1.355`, `β = η = 0.72`,
  `b/y = 0.4`) `1.7 < ε < 1.75`. In the data the standard deviation of
  `v/u` is about 19 times that of labour productivity (Shimer, Table 1).
  `hm_volatility`: in this model with Hagedorn–Manovskii's value-of-leisure
  ratio `b ≥ 0.955y`, `ε > 22` (HM's procyclical vacancy costs and their
  calibration targets are not modelled).
* `rigid_elasticity` (Hall): with a fixed wage `w` and job creation
  `c(r + s)θ^η/A = y − w`, `ε = y/(η(y − w))`; `rigid_gt`: if `b < w`
  this exceeds the Nash-bargaining elasticity at the same `y, b`: wage
  rigidity works by shrinking the fundamental surplus.

**Deviations.** Steady-state (comparative-static) elasticities, as in
Shimer §III and LS; stochastic dynamics are not modelled; the inverse
function `y ↦ θ(y)` is not constructed — the elasticity is computed along
the locus.
-/
module

public import EconLean.Macro.Labor.DMP

@[expose] public section

noncomputable section

namespace Econ
namespace DMP

open Real

namespace Economy

variable (E : Economy)

/-- Productivity that makes `θ` an equilibrium. -/
def ylocus (r β θ : ℝ) : ℝ := E.b + E.jc r β θ / (1 - β)

theorem isEquilibrium_iff {r β θ : ℝ} (hβ : β < 1) (hθ : 0 < θ) :
    E.IsEquilibrium r β θ ↔ E.y = E.ylocus r β θ := by
  have h : (1 - β) ≠ 0 := by linarith
  unfold IsEquilibrium ylocus
  constructor
  · rintro ⟨-, e⟩; rw [e]; field_simp; ring
  · intro e; refine ⟨hθ, ?_⟩; rw [e]; field_simp; ring

/-- Derivative of the job-creation left side. -/
def jc' (r β θ : ℝ) : ℝ := E.c * (r + E.s) * (E.η * θ ^ (E.η - 1)) / E.A + β * E.c

theorem hasDerivAt_jc (r β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (E.jc r β) (E.jc' r β θ) θ := by
  have h1 := (hasDerivAt_rpow_const (p := E.η) (Or.inl hθ.ne')).const_mul (E.c * (r + E.s))
  have h2 := h1.div_const E.A
  have h3 := ((hasDerivAt_id θ).const_mul (β * E.c))
  convert h2.add h3 using 1
  · funext x; simp [jc]
  · simp [jc']

theorem hasDerivAt_ylocus (r β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (E.ylocus r β) (E.jc' r β θ / (1 - β)) θ := by
  have := ((E.hasDerivAt_jc r β hθ).div_const (1 - β)).const_add E.b
  exact this

/-- The elasticity of equilibrium tightness with respect to productivity,
`y/(θ · dy/dθ)` along the productivity locus. -/
def elasticity (r β θ : ℝ) : ℝ := E.ylocus r β θ / (θ * (E.jc' r β θ / (1 - β)))

/-- The fundamental-surplus multiplier `Υ`. -/
def Υ (r β θ : ℝ) : ℝ :=
  (r + E.s + β * E.findRate θ) / (E.η * (r + E.s) + β * E.findRate θ)

/-- `θ · jc'(θ)` in terms of the job-finding rate. -/
theorem theta_jc' (r β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    θ * E.jc' r β θ = E.c * θ ^ E.η / E.A * (E.η * (r + E.s) + β * E.findRate θ) := by
  have hA := E.hA.ne'
  have hP : 0 < θ ^ E.η := rpow_pos_of_pos hθ _
  have e1 : θ ^ (E.η - 1) = θ ^ E.η / θ := by rw [rpow_sub_one hθ.ne']
  have e2 : E.findRate θ = E.A * θ / θ ^ E.η := by
    simp only [findRate]; rw [rpow_sub hθ, rpow_one]; ring
  rw [jc', e1, e2]
  field_simp

theorem jc_eq' (r β : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    E.jc r β θ = E.c * θ ^ E.η / E.A * (r + E.s + β * E.findRate θ) := by
  have hA := E.hA.ne'
  have hP : 0 < θ ^ E.η := rpow_pos_of_pos hθ _
  have e2 : E.findRate θ = E.A * θ / θ ^ E.η := by
    simp only [findRate]; rw [rpow_sub hθ, rpow_one]; ring
  rw [jc, e2]
  field_simp

theorem findRate_pos {θ : ℝ} (hθ : 0 < θ) : 0 < E.findRate θ :=
  mul_pos E.hA (rpow_pos_of_pos hθ _)

/-- **The fundamental-surplus decomposition.** -/
theorem elasticity_eq {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (h : E.IsEquilibrium r β θ) :
    E.elasticity r β θ = E.y / (E.y - E.b) * E.Υ r β θ := by
  have hθ := h.1
  have hβ' : (1 - β) ≠ 0 := by linarith
  have hyb : E.y - E.b ≠ 0 := by linarith [E.hyb]
  have hK : 0 < E.c * θ ^ E.η / E.A := div_pos (mul_pos E.hc (rpow_pos_of_pos hθ _)) E.hA
  have hD : 0 < E.η * (E.s + r) + β * E.findRate θ := by
    have := E.findRate_pos hθ
    have := E.hη₀; have := E.hs
    positivity
  have hD' : E.η * (r + E.s) + β * E.findRate θ ≠ 0 := by rw [add_comm r]; exact hD.ne'
  have hy := (E.isEquilibrium_iff hβ hθ).1 h
  have hj := h.2
  unfold elasticity Υ
  rw [← hy, mul_div_assoc', E.theta_jc' r β hθ]
  rw [E.jc_eq' r β hθ] at hj
  have hyb' : E.y - E.b = E.c * θ ^ E.η / E.A * (r + E.s + β * E.findRate θ) / (1 - β) := by
    rw [eq_div_iff hβ']; linear_combination -hj
  have hN : r + E.s + β * E.findRate θ ≠ 0 := by
    have := E.findRate_pos hθ; have := E.hs; positivity
  have hc := E.hc.ne'
  have hA := E.hA.ne'
  have hP := (rpow_pos_of_pos hθ E.η).ne'
  rw [hyb']
  field_simp

theorem one_lt_Υ {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hθ : 0 < θ) : 1 < E.Υ r β θ := by
  have hf := E.findRate_pos hθ
  have := E.hη₀; have := E.hη₁; have := E.hs
  have hD : 0 < E.η * (r + E.s) + β * E.findRate θ := by positivity
  rw [Υ, one_lt_div hD]
  nlinarith

theorem Υ_le {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hθ : 0 < θ) : E.Υ r β θ ≤ 1 / E.η := by
  have hf := E.findRate_pos hθ
  have := E.hη₀; have := E.hη₁; have := E.hs
  have hD : 0 < E.η * (r + E.s) + β * E.findRate θ := by positivity
  rw [Υ, div_le_div_iff₀ hD E.hη₀]
  nlinarith [mul_nonneg hβ0 hf.le]

/-- **Bounds**: `y/(y − b) < ε ≤ y/(η(y − b))`. -/
theorem elasticity_bounds {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1) (hy : 0 < E.y)
    (h : E.IsEquilibrium r β θ) :
    E.y / (E.y - E.b) < E.elasticity r β θ ∧
      E.elasticity r β θ ≤ E.y / (E.η * (E.y - E.b)) := by
  have hyb : 0 < E.y - E.b := by linarith [E.hyb]
  have hq : 0 < E.y / (E.y - E.b) := div_pos hy hyb
  rw [E.elasticity_eq hr hβ0 hβ h]
  refine ⟨lt_mul_of_one_lt_right hq (E.one_lt_Υ hr hβ0 h.1), ?_⟩
  have := mul_le_mul_of_nonneg_left (E.Υ_le hr hβ0 h.1) hq.le
  calc _ ≤ E.y / (E.y - E.b) * (1 / E.η) := this
    _ = _ := by field_simp

/-- **The Shimer puzzle**: with `b ≤ 0.4 y` and `η ≥ 0.72` the elasticity is
below `2.5`. -/
theorem shimer_puzzle {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1) (hy : 0 < E.y)
    (hb : E.b ≤ 2 / 5 * E.y) (hη : 18 / 25 ≤ E.η) (h : E.IsEquilibrium r β θ) :
    E.elasticity r β θ < 5 / 2 := by
  have hyb : 0 < E.y - E.b := by linarith [E.hyb]
  refine (E.elasticity_bounds hr hβ0 hβ hy h).2.trans_lt ?_
  rw [div_lt_iff₀ (mul_pos E.hη₀ hyb)]
  nlinarith

/-- **Hagedorn–Manovskii**: with `b ≥ 0.955 y` the elasticity exceeds `22`. -/
theorem hm_volatility {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1) (hy : 0 < E.y)
    (hb : 191 / 200 * E.y ≤ E.b) (h : E.IsEquilibrium r β θ) :
    22 < E.elasticity r β θ := by
  have hyb : 0 < E.y - E.b := by linarith [E.hyb]
  refine lt_of_le_of_lt ?_ (E.elasticity_bounds hr hβ0 hβ hy h).1
  rw [le_div_iff₀ hyb]
  linarith

theorem jc'_pos {r β θ : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hθ : 0 < θ) : 0 < E.jc' r β θ := by
  have := E.hc; have := E.hs; have := E.hA; have := E.hη₀
  have := rpow_pos_of_pos hθ (E.η - 1)
  unfold jc'
  have : 0 < E.c * (r + E.s) * (E.η * θ ^ (E.η - 1)) / E.A := by positivity
  have : 0 ≤ β * E.c := by positivity
  linarith

theorem ylocus_strictMonoOn {r β : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    StrictMonoOn (E.ylocus r β) (Set.Ioi 0) := by
  intro a ha b hb hab
  have := E.jc_strictMonoOn hr hβ0 (Set.mem_Ici.2 (le_of_lt ha)) (Set.mem_Ici.2 (le_of_lt hb)) hab
  unfold ylocus
  have : E.jc r β a / (1 - β) < E.jc r β b / (1 - β) := div_lt_div_of_pos_right this (by linarith)
  linarith

theorem Υ_zero (r θ : ℝ) (hr : 0 ≤ r) : E.Υ r 0 θ = 1 / E.η := by
  have := E.hη₀.ne'; have : r + E.s ≠ 0 := by linarith [E.hs]
  simp [Υ]; field_simp

/-- **Unemployment along the Beveridge curve**: `du/dθ = −(1 − η)(1 − u)u/θ`. -/
theorem hasDerivAt_unemp {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt E.unemp (-(1 - E.η) * (1 - E.unemp θ) * E.unemp θ / θ) θ := by
  have hf : HasDerivAt E.findRate (E.A * ((1 - E.η) * θ ^ (1 - E.η - 1))) θ :=
    (hasDerivAt_rpow_const (p := 1 - E.η) (Or.inl hθ.ne')).const_mul E.A
  have hS : 0 < E.s + E.findRate θ := by have := E.findRate_pos hθ; linarith [E.hs]
  have h := (hasDerivAt_const θ E.s).div ((hasDerivAt_const θ E.s).add hf) hS.ne'
  refine h.congr_deriv ?_
  have e : θ ^ (1 - E.η - 1) = E.findRate θ / E.A / θ := by
    rw [rpow_sub_one hθ.ne']; simp only [findRate]; field_simp [E.hA.ne']
  rw [e]
  simp only [unemp, Pi.add_apply]
  have := E.hA.ne'
  have := hS.ne'
  field_simp
  ring

/-- Shimer's quarterly calibration. -/
theorem shimer_calibrated {r β θ : ℝ} (h : E.IsEquilibrium r β θ) (hy : E.y = 1) (hb : E.b = 2 / 5)
    (hη : E.η = 18 / 25) (hβ : β = 18 / 25) (hr : r = 3 / 250) (hs : E.s = 1 / 10)
    (hf : E.findRate θ = 271 / 200) :
    17 / 10 < E.elasticity r β θ ∧ E.elasticity r β θ < 7 / 4 := by
  rw [E.elasticity_eq (by rw [hr]; norm_num) (by rw [hβ]; norm_num) (by rw [hβ]; norm_num) h,
    Υ, hy, hb, hη, hβ, hr, hs, hf]
  norm_num

/-- Hall's rigid-wage productivity locus `y = w + c(r + s)θ^η/A`. -/
def ylocusRigid (r w θ : ℝ) : ℝ := w + E.c * (r + E.s) * θ ^ E.η / E.A

/-- **Rigid wages** (Hall): at a rigid-wage equilibrium
`c(r + s)θ^η/A = y − w`, the locus has slope `η(y − w)/θ`, so the
elasticity is `y/(η(y − w))`. -/
theorem rigid_elasticity {r w θ : ℝ} (hθ : 0 < θ)
    (hjc : E.c * (r + E.s) * θ ^ E.η / E.A = E.y - w) :
    HasDerivAt (E.ylocusRigid r w) (E.η * (E.y - w) / θ) θ ∧
      E.y / (θ * (E.η * (E.y - w) / θ)) = E.y / (E.η * (E.y - w)) := by
  constructor
  · have h1 := ((hasDerivAt_rpow_const (p := E.η) (Or.inl hθ.ne')).const_mul
      (E.c * (r + E.s))).div_const E.A |>.const_add w
    convert h1 using 1
    · funext x; simp [ylocusRigid]
    · rw [← hjc, rpow_sub_one hθ.ne']; field_simp
  · rw [mul_div_cancel₀ _ hθ.ne']

/-- **Rigid wages amplify**: with `b < w`, the rigid-wage elasticity exceeds
the Nash-bargaining elasticity at the same `y` and `b`. -/
theorem rigid_gt {r β θ θ' w : ℝ} (hr : 0 ≤ r) (hβ0 : 0 ≤ β) (hβ : β < 1) (hy : 0 < E.y)
    (hθ : 0 < θ) (hw : E.b < w) (hjc : E.c * (r + E.s) * θ ^ E.η / E.A = E.y - w)
    (h : E.IsEquilibrium r β θ') :
    E.elasticity r β θ' < E.y / (E.η * (E.y - w)) := by
  have hyw : 0 < E.y - w := by
    rw [← hjc]; have := E.hc; have := E.hs; have := E.hA; have := rpow_pos_of_pos hθ E.η
    have : 0 < r + E.s := by linarith
    positivity
  refine (E.elasticity_bounds hr hβ0 hβ hy h).2.trans_lt ?_
  apply div_lt_div_of_pos_left hy (mul_pos E.hη₀ hyw)
  exact mul_lt_mul_of_pos_left (by linarith) E.hη₀

end Economy
end DMP
end Econ

end
