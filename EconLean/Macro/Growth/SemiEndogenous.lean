/-
# Semi-endogenous growth: no scale effects

Jones (1995), "R&D-Based Models of Economic Growth", JPE; Jones (2002),
"Sources of U.S. Economic Growth in a World of Ideas", AER; Acemoglu,
*Introduction to Modern Economic Growth*, §13.

**Setting.** Ideas are produced by researchers `L_A(t) = s L₀ e^{n t}`
(`s, L₀ > 0`, `n ≥ 0`) according to
`Ȧ = θ L_A^λ A^φ` with `θ > 0`, `λ > 0` and `φ < 1` (diminishing returns
to the existing stock of ideas, the key difference from Romer (1990),
where `φ = 1`). Writing `L_A^λ = (s L₀)^λ e^{λ n t}`, the growth rate of
ideas is `g_A(t) = θ (s L₀)^λ e^{λ n t} A(t)^{φ − 1}` (`gA`).

**Results.**
* `exists_path`: every initial stock `A(0) > 0` starts an idea path
  (paths are posed forward in time, on `[0, ∞)`).
* `gA_eq`: `g_A = Ȧ/A` for `t > 0` (helper: `labor_pow`,
  `(s L₀ e^{n t})^λ = (s L₀)^λ e^{λ n t}`).
* `hasDerivAt_gA`: `ġ_A = g_A (λ n − (1 − φ) g_A)` (a logistic law).
* `tendsto_gA`: for every initial stock `A(0) > 0`, the growth rate of
  ideas converges to `g* = λ n/(1 − φ)`.
* `no_scale_effect`: two economies differing only in the research share
  `s`, the population level `L₀` or the productivity `θ` share the
  long-run growth rate `λ n/(1 − φ)`; `tendsto_gA_zero` (the `n = 0`
  case of `tendsto_gA`, kept for readability): with `n = 0` idea growth
  vanishes however large the population.

**Deviations.** No duplication externality beyond `λ`, research share `s`
exogenous and constant, and labor grows exponentially. The output side
of the model is not formalized; the result is about the growth rate of
the idea stock, which pins long-run per-capita growth.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace Econ
namespace SemiEndogenous

open Real Filter Topology Set

structure Params where
  θ : ℝ
  lam : ℝ
  φ : ℝ
  n : ℝ
  s : ℝ
  L0 : ℝ
  hθ : 0 < θ
  hlam : 0 < lam
  hφ : φ < 1
  hn : 0 ≤ n
  hs : 0 < s
  hL0 : 0 < L0

namespace Params
variable (P : Params)

/-- Research labor to the power `λ`, in closed form. -/
def c : ℝ := P.θ * (P.s * P.L0) ^ P.lam

theorem c_pos : 0 < P.c := mul_pos P.hθ (rpow_pos_of_pos (mul_pos P.hs P.hL0) _)

theorem labor_pow (t : ℝ) :
    (P.s * P.L0 * exp (P.n * t)) ^ P.lam = (P.s * P.L0) ^ P.lam * exp (P.lam * P.n * t) := by
  rw [mul_rpow (mul_pos P.hs P.hL0).le (exp_pos _).le, ← exp_mul]; ring_nf

/-- An idea path from date `0` on: `A > 0` on `[0, ∞)`, right-continuous at
`0`, and `Ȧ = θ L_A^λ A^φ` for `t > 0`. -/
structure IsPath (A : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < A t
  cont0 : ContinuousWithinAt A (Ici 0) 0
  ode : ∀ t, 0 < t → HasDerivAt A (P.θ * (P.s * P.L0 * exp (P.n * t)) ^ P.lam * A t ^ P.φ) t

/-- The growth rate of ideas, in closed form (`gA_eq`: it equals `Ȧ/A`). -/
def gA (A : ℝ → ℝ) (t : ℝ) : ℝ := P.c * exp (P.lam * P.n * t) * A t ^ (P.φ - 1)

theorem gA_pos {A : ℝ → ℝ} (hA : P.IsPath A) {t : ℝ} (ht : 0 ≤ t) : 0 < P.gA A t :=
  mul_pos (mul_pos P.c_pos (exp_pos _)) (rpow_pos_of_pos (hA.pos t ht) _)

theorem ode' {A : ℝ → ℝ} (hA : P.IsPath A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt A (P.c * exp (P.lam * P.n * t) * A t ^ P.φ) t := by
  have := hA.ode t ht
  rw [P.labor_pow] at this
  unfold c; convert this using 1; ring

/-- **The growth rate is `Ȧ/A`.** -/
theorem gA_eq {A : ℝ → ℝ} (hA : P.IsPath A) {t : ℝ} (ht : 0 < t) :
    P.gA A t = deriv A t / A t := by
  rw [(P.ode' hA ht).deriv]
  have hpos := hA.pos t ht.le
  unfold gA
  rw [eq_div_iff hpos.ne', mul_assoc, mul_assoc, ← rpow_add_one hpos.ne']
  ring_nf

/-- **The logistic law** `ġ_A = g_A (λ n − (1 − φ) g_A)`. -/
theorem hasDerivAt_gA {A : ℝ → ℝ} (hA : P.IsPath A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (P.gA A) (P.gA A t * (P.lam * P.n - (1 - P.φ) * P.gA A t)) t := by
  have hpos := hA.pos t ht.le
  have h1 : HasDerivAt (fun s => exp (P.lam * P.n * s)) (exp (P.lam * P.n * t) * (P.lam * P.n)) t := by
    have := ((hasDerivAt_id t).const_mul (P.lam * P.n)).exp
    simpa using this
  have h2 : HasDerivAt (fun s => A s ^ (P.φ - 1))
      (P.c * exp (P.lam * P.n * t) * A t ^ P.φ * (P.φ - 1) * A t ^ (P.φ - 1 - 1)) t :=
    (P.ode' hA ht).rpow_const (Or.inl hpos.ne')
  have h := (h1.const_mul P.c).mul h2
  unfold gA
  convert h using 1
  have e : A t ^ P.φ * A t ^ (P.φ - 1 - 1) = A t ^ (P.φ - 1) * A t ^ (P.φ - 1) := by
    rw [← rpow_add hpos, ← rpow_add hpos]; ring_nf
  have : P.c * exp (P.lam * P.n * t) * A t ^ P.φ * (P.φ - 1) * A t ^ (P.φ - 1 - 1) =
      (P.φ - 1) * (P.c * exp (P.lam * P.n * t)) * (A t ^ P.φ * A t ^ (P.φ - 1 - 1)) := by ring
  rw [this, e]
  ring

/-- **Convergence of the growth rate to `λ n/(1 − φ)`**, for every idea
path. -/
theorem tendsto_gA {A : ℝ → ℝ} (hA : P.IsPath A) :
    Tendsto (P.gA A) atTop (𝓝 (P.lam * P.n / (1 - P.φ))) := by
  have hφ : 0 < 1 - P.φ := by linarith [P.hφ]
  set g := P.gA A
  have gpos : ∀ t, 0 < t → 0 < g t := fun t ht => P.gA_pos hA ht.le
  -- `w = 1/g` solves the linear ODE `ẇ = −λ n w + (1 − φ)` for `t > 0`
  have hw : ∀ t, 0 < t →
      HasDerivAt (fun s => (g s)⁻¹) (-(P.lam * P.n) * (g t)⁻¹ + (1 - P.φ)) t := by
    intro t ht
    have hne : P.gA A t ≠ 0 := (gpos t ht).ne'
    show HasDerivAt (fun s => (P.gA A s)⁻¹) (-(P.lam * P.n) * (P.gA A t)⁻¹ + (1 - P.φ)) t
    convert (P.hasDerivAt_gA hA ht).inv hne using 1
    field_simp
    ring
  have one_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  rcases P.hn.lt_or_eq with hn | hn0
  · set a := P.lam * P.n
    have ha : 0 < a := mul_pos P.hlam hn
    set κ := (1 - P.φ) / a
    have hv : ∀ t, 0 < t → HasDerivAt (fun s => ((g s)⁻¹ - κ) * exp (a * s)) 0 t := by
      intro t ht
      have he : HasDerivAt (fun s => exp (a * s)) (exp (a * t) * a) t := by
        simpa using ((hasDerivAt_id t).const_mul a).exp
      convert ((hw t ht).sub_const κ).mul he using 1
      simp only [κ]; field_simp; ring
    have hconst : ∀ t, 0 < t → ((g t)⁻¹ - κ) * exp (a * t) = ((g 1)⁻¹ - κ) * exp (a * 1) :=
      fun t ht => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hv x hx).deriv) ht one_mem
    set V := ((g 1)⁻¹ - κ) * exp (a * 1)
    have hwt : ∀ t, 0 < t → (g t)⁻¹ = κ + V * exp (-(a * t)) := by
      intro t ht
      have := hconst t ht
      rw [exp_neg, ← this]; field_simp; ring
    have hlim : Tendsto (fun t => (g t)⁻¹) atTop (𝓝 κ) := by
      have hexp : Tendsto (fun t : ℝ => exp (-(a * t))) atTop (𝓝 0) := by
        have : Tendsto (fun t : ℝ => -(a * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)
        exact tendsto_exp_atBot.comp this
      have := (hexp.const_mul V).const_add κ
      simp only [mul_zero, add_zero] at this
      exact this.congr' ((eventually_gt_atTop 0).mono fun t ht => (hwt t ht).symm)
    have hκ : 0 < κ := div_pos hφ ha
    have := hlim.inv₀ hκ.ne'
    simp only [inv_inv] at this
    convert this using 2
    simp only [κ]; field_simp
  · -- `n = 0`: `w` grows linearly, so `g → 0`
    rw [← hn0, mul_zero, zero_div]
    have hw' : ∀ t, 0 < t → HasDerivAt (fun s => (g s)⁻¹ - (1 - P.φ) * s) 0 t := by
      intro t ht
      have := (hw t ht).sub ((hasDerivAt_id t).const_mul (1 - P.φ))
      convert this using 1
      · funext s; simp
      · rw [← hn0]; ring
    have hlin : ∀ t, 0 < t → (g t)⁻¹ = (g 1)⁻¹ - (1 - P.φ) * 1 + (1 - P.φ) * t := by
      intro t ht
      have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hw' x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hw' x hx).deriv) ht one_mem
      linarith
    have htop : Tendsto (fun t => (g t)⁻¹) atTop atTop := by
      have : Tendsto (fun t : ℝ => (g 1)⁻¹ - (1 - P.φ) * 1 + (1 - P.φ) * t) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hφ)
      exact this.congr' ((eventually_gt_atTop 0).mono fun t ht => (hlin t ht).symm)
    have := htop.inv_tendsto_atTop
    refine this.congr fun t => ?_
    simp

/-- **No growth without population growth**: with `n = 0`, idea growth
vanishes in the long run, however large the population. -/
theorem tendsto_gA_zero {A : ℝ → ℝ} (hA : P.IsPath A) (hn0 : P.n = 0) :
    Tendsto (P.gA A) atTop (𝓝 0) := by
  have := P.tendsto_gA hA; rwa [hn0, mul_zero, zero_div] at this

/-- **Every initial stock starts an idea path** (non-vacuity). -/
theorem exists_path {A0 : ℝ} (hA0 : 0 < A0) : ∃ A, P.IsPath A ∧ A 0 = A0 := by
  have hφ : 0 < 1 - P.φ := by linarith [P.hφ]
  set a := P.lam * P.n
  obtain ⟨E, hE0, hEd, hEnn⟩ : ∃ E : ℝ → ℝ, E 0 = 0 ∧ (∀ t, HasDerivAt E (exp (a * t)) t) ∧
      ∀ t, 0 ≤ t → 0 ≤ E t := by
    rcases (mul_nonneg P.hlam.le P.hn).lt_or_eq with ha | ha
    · refine ⟨fun t => (exp (a * t) - 1) / a, by simp, fun t => ?_, fun t ht => ?_⟩
      · have := (((hasDerivAt_id t).const_mul a).exp.sub_const 1).div_const a
        refine (this : HasDerivAt (fun t => (exp (a * t) - 1) / a) _ t).congr_deriv ?_
        show exp (a * t) * (a * 1) / a = exp (a * t)
        rw [mul_one, mul_div_cancel_right₀ _ (show a ≠ 0 from ha.ne')]
      · apply div_nonneg _ ha.le
        have : 1 ≤ exp (a * t) := one_le_exp (mul_nonneg ha.le ht)
        linarith
    · refine ⟨fun t => t, rfl, fun t => ?_, fun t ht => ht⟩
      rw [show a = 0 from ha.symm, zero_mul, exp_zero]; exact hasDerivAt_id' t
  set p := (1 - P.φ)⁻¹
  set B : ℝ → ℝ := fun t => A0 ^ (1 - P.φ) + (1 - P.φ) * P.c * E t
  have hB0 : 0 < A0 ^ (1 - P.φ) := rpow_pos_of_pos hA0 _
  have hBpos : ∀ t, 0 ≤ t → 0 < B t := fun t ht =>
    add_pos_of_pos_of_nonneg hB0 (mul_nonneg (mul_pos hφ P.c_pos).le (hEnn t ht))
  have hBd : ∀ t, HasDerivAt B ((1 - P.φ) * P.c * exp (a * t)) t := fun t =>
    ((hEd t).const_mul ((1 - P.φ) * P.c)).const_add _
  refine ⟨fun t => B t ^ p, ⟨fun t ht => rpow_pos_of_pos (hBpos t ht) _, ?_, fun t ht => ?_⟩, ?_⟩
  · exact ((hBd 0).continuousAt.rpow_const (Or.inl (hBpos 0 le_rfl).ne')).continuousWithinAt
  · have hb := hBpos t ht.le
    have hd := (hBd t).rpow_const (p := p) (Or.inl hb.ne')
    convert hd using 1
    rw [P.labor_pow, ← rpow_mul hb.le]
    have hp : p - 1 = p * P.φ := by simp only [p]; field_simp; ring
    rw [hp]
    have : (1 - P.φ) * P.c * exp (a * t) * p = P.c * exp (a * t) := by
      simp only [p]; field_simp
    rw [this]; unfold c; simp only [a]; ring
  · simp only [B, hE0, mul_zero, add_zero, p]
    exact rpow_rpow_inv hA0.le hφ.ne'

/-- **No scale effects**: two economies that differ only in research share,
population level and research productivity have the same long-run growth
rate of ideas. -/
theorem no_scale_effect (Q : Params) (hlam : P.lam = Q.lam) (hφ : P.φ = Q.φ) (hn : P.n = Q.n)
    {A B : ℝ → ℝ} (hA : P.IsPath A) (hB : Q.IsPath B) :
    Tendsto (P.gA A) atTop (𝓝 (P.lam * P.n / (1 - P.φ))) ∧
      Tendsto (Q.gA B) atTop (𝓝 (P.lam * P.n / (1 - P.φ))) :=
  ⟨P.tendsto_gA hA, by rw [hlam, hφ, hn]; exact Q.tendsto_gA hB⟩

end Params
end SemiEndogenous
end Econ

end
