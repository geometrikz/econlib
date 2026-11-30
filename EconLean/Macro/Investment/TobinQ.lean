/-
# Tobin's q: marginal equals average q (Hayashi)

Hayashi (1982), "Tobin's Marginal q and Average q: A Neoclassical
Interpretation", Econometrica; Abel (1979); Romer, *Advanced
Macroeconomics*, §9.2–9.5; Hall and Jorgenson (1967).

**Setting (discrete time).** A price-taking firm with capital `K_t` hires
labour `L_t` at wage `w_t`, invests `I_t` at unit price, pays installation
costs `φ(I_t, K_t)`, and capital evolves as `K_{t+1} = (1 − δ)K_t + I_t`.
Cash flow is `π_t = F(K_t, L_t) − w_t L_t − I_t − φ(I_t, K_t)`, discounted
at `β ∈ (0, 1)`. Along an optimal path the first-order conditions hold
(`SatisfiesFOC`; the partial-derivative values are data, linked to `F`, `φ`
only where a theorem assumes `HasFDerivAt`): `F_L = w` (labour), `1 + φ_I = λ_t` (investment; `λ_t` is
marginal q, the shadow value of `K_{t+1}`), and the Euler equation
`λ_t = β(F_K − φ_K + (1 − δ)λ_{t+1})` evaluated at `t + 1`. The values of
the partial derivatives along the path are data `FK, FL, φI, φK`.
Pure rents are `R_t = (F − F_K K − F_L L) − (φ − φ_I I − φ_K K)`.

**Results.**
* `value_identity`: for every horizon `T`,
  `Σ_{t ≤ T} β^t π_t + β^T λ_T K_{T+1} = m_0 K_0 + Σ_{t ≤ T} β^t R_t`, where
  `m_0 = F_K − φ_K + (1 − δ)λ_0` at date 0 is the **cum-dividend** marginal
  value of installed capital `K_0`; `exdiv_identity`: the ex-dividend
  version `Σ_{1 ≤ t ≤ T} β^t π_t + β^T λ_T K_{T+1} = λ_0 K_1 + Σ_{1 ≤ t ≤ T} β^t R_t`.
* `value_tendsto`: with transversality `β^T λ_T K_{T+1} → 0`, firm value is
  `V_0 = m_0 K_0 + Σ β^t R_t`.
* `euler_of_homogeneous`: a differentiable function homogeneous of degree
  one satisfies Euler's identity `f = f_x x + f_y y`.
* `hayashi`, `hayashi_of_homogeneous`: if `F` and `φ` are homogeneous of
  degree one (constant returns in production and installation) rents
  vanish and the cum-dividend value is `V_0 = m_0 K_0`;
  `hayashi_exdiv`: **marginal q equals average q** in Hayashi's sense,
  `λ_0 = V_0^{ex}/K_1` with `V_0^{ex} = Σ_{t ≥ 1} β^t π_t`.
* `average_ge_marginal`: assuming non-negative rents, `V_0 ≥ m_0 K_0`
  (rents are non-negative e.g. for concave `F` with `F(0,0) = 0` and
  homogeneous `φ`; a convex non-CRS `φ` can make them negative).
* `quad_hasDerivAt_I`, `quad_hasDerivAt_K`, `quadratic_euler`: for
  `φ = (χ/2) I²/K` the partials are `χI/K` and `−(χ/2)(I/K)²` and satisfy
  Euler's identity; `q_investment`: `I/K = (λ − 1)/χ`;
  `q_investment_observable`: with constant returns and quadratic costs,
  `I_0/K_0 = (V_0^{ex}/K_1 − 1)/χ`: investment is governed by measured
  average q (note the timing `K_1` in the denominator).
* `user_cost`: without adjustment costs (`φ_I = φ_K = 0`), the FOC gives
  `λ ≡ 1` and the Euler equation gives the Hall–Jorgenson user cost
  `F_K(t + 1) = r + δ` (for the capital chosen at `t`), `β = 1/(1 + r)`.

**Deviations.** Deterministic, discrete time; the optimality of the path
is represented by its first-order conditions (sufficiency under concavity
is not formalized); firm value is the limit of partial sums; taxes
(central in Hayashi 1982) are omitted; homogeneity is assumed on all of
`ℝ²`.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace TobinQ

open Finset Filter Topology

/-- A firm: technology, installation costs and parameters. -/
structure Firm where
  F : ℝ → ℝ → ℝ
  φ : ℝ → ℝ → ℝ
  β : ℝ
  δ : ℝ
  hβ0 : 0 < β
  hβ1 : β < 1
  hδ0 : 0 ≤ δ
  hδ1 : δ ≤ 1

/-- A path with the values of the partial derivatives along it. -/
structure Path where
  K : ℕ → ℝ
  L : ℕ → ℝ
  I : ℕ → ℝ
  w : ℕ → ℝ
  lam : ℕ → ℝ
  FK : ℕ → ℝ
  FL : ℕ → ℝ
  φI : ℕ → ℝ
  φK : ℕ → ℝ

namespace Firm

variable (M : Firm) (p : Path)

/-- Cash flow. -/
def cash (t : ℕ) : ℝ := M.F (p.K t) (p.L t) - p.w t * p.L t - p.I t - M.φ (p.I t) (p.K t)

/-- Pure rents. -/
def rent (t : ℕ) : ℝ :=
  (M.F (p.K t) (p.L t) - p.FK t * p.K t - p.FL t * p.L t) -
    (M.φ (p.I t) (p.K t) - p.φI t * p.I t - p.φK t * p.K t)

/-- Law of motion and first-order conditions. -/
def SatisfiesFOC : Prop :=
  (∀ t, p.K (t + 1) = (1 - M.δ) * p.K t + p.I t) ∧ (∀ t, p.FL t = p.w t) ∧
    (∀ t, 1 + p.φI t = p.lam t) ∧
    ∀ t, p.lam t = M.β * (p.FK (t + 1) - p.φK (t + 1) + (1 - M.δ) * p.lam (t + 1))

/-- Marginal value of installed capital at date 0. -/
def mv0 : ℝ := p.FK 0 - p.φK 0 + (1 - M.δ) * p.lam 0

theorem period_identity (h : M.SatisfiesFOC p) (t : ℕ) :
    M.cash p t + p.lam t * p.K (t + 1) =
      (p.FK t - p.φK t + (1 - M.δ) * p.lam t) * p.K t + M.rent p t := by
  obtain ⟨hK, hL, hI, -⟩ := h
  rw [cash, rent, hK t, ← hL t, ← hI t]; ring

/-- **The value identity** at every horizon. -/
theorem value_identity (h : M.SatisfiesFOC p) (T : ℕ) :
    ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t + M.β ^ T * (p.lam T * p.K (T + 1)) =
      M.mv0 p * p.K 0 + ∑ t ∈ range (T + 1), M.β ^ t * M.rent p t := by
  induction T with
  | zero => simp [mv0]; linear_combination M.period_identity p h 0
  | succ T ih =>
    rw [sum_range_succ, sum_range_succ (fun t => M.β ^ t * M.rent p t)]
    have e := M.period_identity p h (T + 1)
    have eu := h.2.2.2 T
    linear_combination ih + M.β ^ (T + 1) * e - M.β ^ T * p.K (T + 1) * eu

/-- **Firm value** with transversality. -/
theorem value_tendsto (h : M.SatisfiesFOC p)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) {S : ℝ}
    (hR : Tendsto (fun T => ∑ t ∈ range (T + 1), M.β ^ t * M.rent p t) atTop (𝓝 S)) :
    Tendsto (fun T => ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t) atTop
      (𝓝 (M.mv0 p * p.K 0 + S)) := by
  have := (tendsto_const_nhds (x := M.mv0 p * p.K 0)).add hR |>.sub htv
  rw [sub_zero] at this
  refine this.congr fun T => ?_
  have := M.value_identity p h T
  linarith

end Firm

/-- **Euler's identity** for a differentiable function homogeneous of
degree one. -/
theorem euler_of_homogeneous {f : ℝ → ℝ → ℝ} {x y fx fy : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → f (t * x) (t * y) = t * f x y)
    (hf : HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2)
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) :
    f x y = fx * x + fy * y := by
  have hray : HasDerivAt (fun t : ℝ => (t * x, t * y)) (x, y) 1 := by
    have h1 := (hasDerivAt_id (1 : ℝ)).mul_const x
    have h2 := (hasDerivAt_id (1 : ℝ)).mul_const y
    simpa using HasDerivAt.prodMk h1 h2
  have hc : HasDerivAt (fun t : ℝ => f (t * x) (t * y)) (fx * x + fy * y) 1 := by
    have := (by simpa using hf : HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) _ ((1:ℝ) * x, (1:ℝ) * y))
    have := HasFDerivAt.comp_hasDerivAt (1 : ℝ) this hray
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at this
    exact this
  have hl : HasDerivAt (fun t : ℝ => f (t * x) (t * y)) (f x y) 1 := by
    have : HasDerivAt (fun t : ℝ => t * f x y) (f x y) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (f x y)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with t ht
    exact hhom t ht
  exact (hl.unique hc)

namespace Firm

variable (M : Firm) (p : Path)

/-- **Hayashi**: with constant returns in production and installation,
rents vanish and average q equals marginal q. -/
theorem hayashi (h : M.SatisfiesFOC p)
    (hF : ∀ t, M.F (p.K t) (p.L t) = p.FK t * p.K t + p.FL t * p.L t)
    (hφ : ∀ t, M.φ (p.I t) (p.K t) = p.φI t * p.I t + p.φK t * p.K t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t) atTop (𝓝 (M.mv0 p * p.K 0)) := by
  have hR : ∀ t, M.rent p t = 0 := fun t => by rw [rent, hF t, hφ t]; ring
  have := M.value_tendsto p h htv (S := 0) (by simp [hR])
  simpa using this

/-- **Hayashi from homogeneity**: the Euler identities follow from
degree-one homogeneity and differentiability. -/
theorem hayashi_of_homogeneous (h : M.SatisfiesFOC p)
    (hFh : ∀ t : ℝ, 0 < t → ∀ x y, M.F (t * x) (t * y) = t * M.F x y)
    (hφh : ∀ t : ℝ, 0 < t → ∀ x y, M.φ (t * x) (t * y) = t * M.φ x y)
    (hFd : ∀ t, HasFDerivAt (fun q : ℝ × ℝ => M.F q.1 q.2)
      (p.FK t • ContinuousLinearMap.fst ℝ ℝ ℝ + p.FL t • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p.K t, p.L t))
    (hφd : ∀ t, HasFDerivAt (fun q : ℝ × ℝ => M.φ q.1 q.2)
      (p.φI t • ContinuousLinearMap.fst ℝ ℝ ℝ + p.φK t • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p.I t, p.K t))
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t) atTop (𝓝 (M.mv0 p * p.K 0)) :=
  M.hayashi p h (fun t => euler_of_homogeneous (fun s hs => hFh s hs _ _) (hFd t))
    (fun t => by
      rw [euler_of_homogeneous (fun s hs => hφh s hs _ _) (hφd t)])
    htv

/-- **Average q is at least marginal q** with non-negative rents. -/
theorem average_ge_marginal (h : M.SatisfiesFOC p) (hR0 : ∀ t, 0 ≤ M.rent p t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) {V : ℝ}
    (hV : Tendsto (fun T => ∑ t ∈ range (T + 1), M.β ^ t * M.cash p t) atTop (𝓝 V)) :
    M.mv0 p * p.K 0 ≤ V := by
  have hlim := hV.add htv
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Eventually.of_forall fun T => ?_)
  have e := M.value_identity p h T
  have : 0 ≤ ∑ t ∈ range (T + 1), M.β ^ t * M.rent p t :=
    sum_nonneg fun t _ => mul_nonneg (pow_nonneg M.hβ0.le _) (hR0 t)
  linarith

end Firm

/-- Quadratic installation costs `(χ/2) I²/K`. -/
def quad (χ I K : ℝ) : ℝ := χ / 2 * I ^ 2 / K

theorem quad_hasDerivAt_I (χ : ℝ) {I K : ℝ} :
    HasDerivAt (fun x => quad χ x K) (χ * I / K) I := by
  have := ((hasDerivAt_pow 2 I).const_mul (χ / 2)).div_const K
  convert this using 1
  · funext x; simp [quad]
  · ring

theorem quad_hasDerivAt_K (χ : ℝ) {I K : ℝ} (hK : K ≠ 0) :
    HasDerivAt (fun y => quad χ I y) (-(χ / 2) * (I / K) ^ 2) K := by
  have := (hasDerivAt_inv hK).const_mul (χ / 2 * I ^ 2)
  convert this using 1
  · funext y; simp [quad, div_eq_mul_inv]
  · field_simp

/-- **Quadratic costs satisfy Euler's identity** with the partials above. -/
theorem quadratic_euler (χ I K : ℝ) (hK : K ≠ 0) :
    quad χ I K = (χ * I / K) * I + (-(χ / 2) * (I / K) ^ 2) * K := by
  unfold quad; field_simp; ring

theorem quad_homogeneous (χ : ℝ) {t : ℝ} (ht : 0 < t) (I K : ℝ) :
    quad χ (t * I) (t * K) = t * quad χ I K := by
  unfold quad
  rcases eq_or_ne K 0 with hK | hK
  · simp [hK]
  · field_simp

/-- **The Q investment rule** `I/K = (λ − 1)/χ`. -/
theorem q_investment {χ I K lam : ℝ} (hχ : χ ≠ 0) (hfoc : 1 + χ * I / K = lam) :
    I / K = (lam - 1) / χ := by
  rw [← hfoc]; field_simp; ring

namespace Firm

variable (M : Firm) (p : Path)

/-- **The ex-dividend value identity.** -/
theorem exdiv_identity (h : M.SatisfiesFOC p) (T : ℕ) :
    ∑ t ∈ range T, M.β ^ (t + 1) * M.cash p (t + 1) + M.β ^ T * (p.lam T * p.K (T + 1)) =
      p.lam 0 * p.K 1 + ∑ t ∈ range T, M.β ^ (t + 1) * M.rent p (t + 1) := by
  have e := M.value_identity p h T
  have e0 := M.period_identity p h 0
  rw [sum_range_succ', sum_range_succ' (fun t => M.β ^ t * M.rent p t)] at e
  simp only [pow_zero, one_mul, mv0] at e e0 ⊢
  linarith

/-- **Hayashi: marginal q equals average q** (ex-dividend). -/
theorem hayashi_exdiv (h : M.SatisfiesFOC p)
    (hF : ∀ t, M.F (p.K t) (p.L t) = p.FK t * p.K t + p.FL t * p.L t)
    (hφ : ∀ t, M.φ (p.I t) (p.K t) = p.φI t * p.I t + p.φK t * p.K t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ range T, M.β ^ (t + 1) * M.cash p (t + 1)) atTop
      (𝓝 (p.lam 0 * p.K 1)) := by
  have hR : ∀ t, M.rent p t = 0 := fun t => by rw [rent, hF t, hφ t]; ring
  have := (tendsto_const_nhds (x := p.lam 0 * p.K 1)).sub htv
  rw [sub_zero] at this
  refine this.congr fun T => ?_
  have := M.exdiv_identity p h T
  simp only [hR, mul_zero, sum_const_zero, add_zero] at this
  linarith

/-- **Investment and measured average q**: with constant returns and
quadratic adjustment costs, `I_0/K_0 = (V^{ex}/K_1 − 1)/χ`. -/
theorem q_investment_observable (h : M.SatisfiesFOC p) {χ : ℝ} (hχ : χ ≠ 0)
    (hφI : p.φI 0 = χ * p.I 0 / p.K 0)
    (hF : ∀ t, M.F (p.K t) (p.L t) = p.FK t * p.K t + p.FL t * p.L t)
    (hφ : ∀ t, M.φ (p.I t) (p.K t) = p.φI t * p.I t + p.φK t * p.K t)
    (htv : Tendsto (fun T => M.β ^ T * (p.lam T * p.K (T + 1))) atTop (𝓝 0))
    (hK1 : p.K 1 ≠ 0) {V : ℝ}
    (hV : Tendsto (fun T => ∑ t ∈ range T, M.β ^ (t + 1) * M.cash p (t + 1)) atTop (𝓝 V)) :
    p.I 0 / p.K 0 = (V / p.K 1 - 1) / χ := by
  have hq := tendsto_nhds_unique (M.hayashi_exdiv p h hF hφ htv) hV
  have hlam : p.lam 0 = V / p.K 1 := by rw [← hq]; field_simp
  rw [← hlam]
  exact q_investment hχ (by rw [← hφI]; exact h.2.2.1 0)

/-- **The Hall–Jorgenson user cost**: without adjustment costs the FOC gives
`λ ≡ 1` and the Euler equation gives `F_K(t + 1) = r + δ`. -/
theorem user_cost (h : M.SatisfiesFOC p) (hI : ∀ t, p.φI t = 0) (hK : ∀ t, p.φK t = 0)
    {r : ℝ} (hr : -1 < r) (hβ : M.β = 1 / (1 + r)) (t : ℕ) : p.FK (t + 1) = r + M.δ := by
  have hl : ∀ t, p.lam t = 1 := fun t => by rw [← h.2.2.1 t, hI t, add_zero]
  have e := h.2.2.2 t
  rw [hl t, hl (t + 1), hK (t + 1), hβ] at e
  have h1 : 1 + r ≠ 0 := by linarith
  field_simp at e
  linarith

end Firm

end TobinQ
end Econ

end
