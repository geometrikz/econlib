/-
# Exchange-rate overshooting (Dornbusch)

Dornbusch (1976), "Expectations and Exchange Rate Dynamics", JPE;
Obstfeld and Rogoff, *Foundations of International Macroeconomics*, §9.2.

**Setting.** Small open economy, logs, output fixed. Money market
`m − p = −λ (i − i*)` with `λ > 0`; uncovered interest parity with perfect
foresight `i − i* = ė`; sticky prices adjusting to excess demand,
`ṗ = κ [δ (e − p) − σ (i − i*)]` with `κ, δ > 0`, `σ ≥ 0` (output demand
rises with the real exchange rate and falls with the interest rate). In
the long run `p̄ = ē = m` (normalizing constants to zero), so money is
neutral. Write `x = p − p̄` and `z = e − ē` for the gaps; then
`i − i* = x/λ`.

We study paths `x(t) = x₀ e^{−νt}`, `z(t) = z₀ e^{−νt}` with `ν > 0`
(`gap`).

**Results.**
* `uip_iff`: UIP holds along such a path iff `z₀ = −x₀/(λν)`: the
  exchange-rate gap is proportional to the price gap with the opposite sign.
* `goods_iff`, `saddle_iff`: given that, the goods market holds iff `ν`
  solves `λν² − κ(λδ + σ)ν − κδ = 0`; `νstar` is its unique positive root
  (`νstar_pos`, `quad_νstar`, `eq_νstar`).
* `equilibrium_iff`, `equilibrium_exists`: after a permanent money
  increase `dm > 0` with the price level stuck on impact (`x₀ = −dm`), the
  exponential path solves both UIP and the goods market iff `ν = νstar` and
  `z₀ = dm/(λ νstar)`, and this path exists.
* `overshooting`, `overshooting_path`: on impact the price level does not
  move but the exchange rate rises by `dm (1 + 1/(λ νstar)) > dm`, more than
  its long-run depreciation `dm`. (`overshooting_path` holds for any
  `ν > 0` and uses only UIP: overshooting comes from UIP plus sticky prices,
  whatever the speed of adjustment.)
* `appreciates`: afterwards the exchange rate appreciates monotonically to
  `m + dm` while the price level rises monotonically to it.

**Deviations.** Perfect foresight; exponential paths (the saddle path of
the linear system) are posited and shown consistent, rather than proving
that every bounded solution has this form. The money market and the long-run
steady state (`p̄ = ē = m`, with the goods-demand constant normalized so the
long-run real exchange rate gap is zero) are substituted by hand: `IsUIP`
and `IsGoods` are stated directly for the gaps. The equations are imposed
for all `t ∈ ℝ`; the extension to `t < 0` is a formal device. `σ ≥ 0` is
kept for economic meaning; mathematically `νstar > 0` holds for any `σ`.
The economy sits in the old steady state `e = p = m` before the shock, and
jumps are measured relative to it.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace Econ
namespace Dornbusch

open Real Filter Topology

/-- An exponentially decaying gap `c e^{−νt}`. -/
def gap (ν c : ℝ) (t : ℝ) : ℝ := c * exp (-ν * t)

theorem hasDerivAt_gap (ν c t : ℝ) : HasDerivAt (gap ν c) (-ν * gap ν c t) t := by
  unfold gap
  have h : HasDerivAt (fun t => -ν * t) (-ν) t := by
    simpa using (hasDerivAt_id t).const_mul (-ν)
  have := (h.exp).const_mul c
  convert this using 1; ring

/-- UIP with the money market: `ė = i − i* = x/λ`. -/
def IsUIP (lam : ℝ) (x z : ℝ → ℝ) : Prop := ∀ t, HasDerivAt z (x t / lam) t

/-- Goods-market price adjustment. -/
def IsGoods (lam κ δ σ : ℝ) (x z : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (κ * (δ * (z t - x t) - σ * (x t / lam))) t

theorem uip_iff {lam ν x0 z0 : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    IsUIP lam (gap ν x0) (gap ν z0) ↔ z0 = -x0 / (lam * ν) := by
  have he : ∀ t, exp (-ν * t) ≠ 0 := fun t => (exp_pos _).ne'
  constructor
  · intro h
    have h0 := (h 0).unique (hasDerivAt_gap ν z0 0)
    simp only [gap, mul_zero, exp_zero, mul_one] at h0
    rw [div_eq_iff hlam.ne'] at h0
    rw [eq_div_iff (by positivity)]; linarith
  · intro h t
    convert hasDerivAt_gap ν z0 t using 1
    simp only [gap]; rw [h]; field_simp

theorem goods_iff {lam κ δ σ ν x0 : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hx0 : x0 ≠ 0) :
    IsGoods lam κ δ σ (gap ν x0) (gap ν (-x0 / (lam * ν))) ↔
      lam * ν ^ 2 - κ * (lam * δ + σ) * ν - κ * δ = 0 := by
  constructor
  · intro h
    have h0 := (h 0).unique (hasDerivAt_gap ν x0 0)
    simp only [gap, mul_zero, exp_zero, mul_one] at h0
    have hl := hlam.ne'; have hn := hν.ne'
    field_simp at h0
    linear_combination h0
  · intro hq t
    convert hasDerivAt_gap ν x0 t using 1
    simp only [gap]
    have hl := hlam.ne'; have hn := hν.ne'
    field_simp
    linear_combination hq

/-- **The saddle path.** -/
theorem saddle_iff {lam κ δ σ ν x0 z0 : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hx0 : x0 ≠ 0) :
    IsUIP lam (gap ν x0) (gap ν z0) ∧ IsGoods lam κ δ σ (gap ν x0) (gap ν z0) ↔
      z0 = -x0 / (lam * ν) ∧ lam * ν ^ 2 - κ * (lam * δ + σ) * ν - κ * δ = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hz := (uip_iff hlam hν).1 h1
    subst hz
    exact ⟨rfl, (goods_iff hlam hν hx0).1 h2⟩
  · rintro ⟨hz, hq⟩
    subst hz
    exact ⟨(uip_iff hlam hν).2 rfl, (goods_iff hlam hν hx0).2 hq⟩

/-- The stable root. -/
def νstar (lam κ δ σ : ℝ) : ℝ :=
  (κ * (lam * δ + σ) + Real.sqrt ((κ * (lam * δ + σ)) ^ 2 + 4 * lam * κ * δ)) / (2 * lam)

theorem νstar_pos {lam κ δ σ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    0 < νstar lam κ δ σ := by
  unfold νstar
  have : 0 ≤ Real.sqrt ((κ * (lam * δ + σ)) ^ 2 + 4 * lam * κ * δ) := Real.sqrt_nonneg _
  have : 0 < κ * (lam * δ + σ) := by positivity
  positivity

theorem quad_νstar {lam κ δ σ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ) :
    lam * νstar lam κ δ σ ^ 2 - κ * (lam * δ + σ) * νstar lam κ δ σ - κ * δ = 0 := by
  unfold νstar
  have hD : 0 ≤ (κ * (lam * δ + σ)) ^ 2 + 4 * lam * κ * δ := by positivity
  have hs := Real.sq_sqrt hD
  generalize Real.sqrt ((κ * (lam * δ + σ)) ^ 2 + 4 * lam * κ * δ) = S at hs ⊢
  have hl := hlam.ne'
  have e : lam * ((κ * (lam * δ + σ) + S) / (2 * lam)) ^ 2 -
      κ * (lam * δ + σ) * ((κ * (lam * δ + σ) + S) / (2 * lam)) - κ * δ =
      (S ^ 2 - (κ * (lam * δ + σ)) ^ 2 - 4 * lam * κ * δ) / (4 * lam) := by
    field_simp; ring
  rw [e, hs]; simp

/-- `νstar` is the **only positive root**. -/
theorem eq_νstar {lam κ δ σ ν : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hν : 0 < ν) (hq : lam * ν ^ 2 - κ * (lam * δ + σ) * ν - κ * δ = 0) :
    ν = νstar lam κ δ σ := by
  have h1 := quad_νstar (σ := σ) hlam hκ hδ
  have hpos := νstar_pos hlam hκ hδ hσ
  set s := νstar lam κ δ σ
  have : (ν - s) * (lam * (ν + s) - κ * (lam * δ + σ)) = 0 := by linear_combination hq - h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · -- then ν + s = κ(λδ+σ)/λ, so ν·s = −κδ/λ < 0 by Vieta, impossible
    have hvieta : lam * (ν * s) = -(κ * δ) := by
      have e1 : lam * ν ^ 2 = κ * (lam * δ + σ) * ν + κ * δ := by linarith
      have e2 : lam * (ν + s) = κ * (lam * δ + σ) := by linarith
      nlinarith
    have : 0 < lam * (ν * s) := by positivity
    nlinarith [mul_pos hκ hδ]

/-- **Overshooting on the saddle path.** If, after a permanent money
increase `dm > 0`, the price gap starts at `−dm` (prices stuck) and the
exchange-rate gap `z` satisfies UIP, then `z₀ = dm/(λν) > 0`: the exchange
rate jumps to `ē + z₀`, i.e. by `dm + z₀ > dm` relative to its old level. -/
theorem overshooting_path {lam ν dm z0 : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hdm : 0 < dm)
    (h : IsUIP lam (gap ν (-dm)) (gap ν z0)) : z0 = dm / (lam * ν) ∧ dm < dm + z0 := by
  have hz := (uip_iff hlam hν).1 h
  rw [neg_neg] at hz
  refine ⟨hz, ?_⟩
  rw [hz]; have : 0 < dm / (lam * ν) := by positivity
  linarith

/-- **The Dornbusch equilibrium.** After a permanent money increase
`dm > 0`, with the price level stuck on impact (`x₀ = −dm`), an exponential
path with `ν > 0` solves UIP and the goods market **iff** `ν = νstar` and
`z₀ = dm/(λ νstar)`. -/
theorem equilibrium_iff {lam κ δ σ ν dm z0 : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hν : 0 < ν) (hdm : 0 < dm) :
    IsUIP lam (gap ν (-dm)) (gap ν z0) ∧ IsGoods lam κ δ σ (gap ν (-dm)) (gap ν z0) ↔
      ν = νstar lam κ δ σ ∧ z0 = dm / (lam * νstar lam κ δ σ) := by
  rw [saddle_iff hlam hν (neg_ne_zero.2 hdm.ne'), neg_neg]
  constructor
  · rintro ⟨hz, hq⟩
    have hνs := eq_νstar hlam hκ hδ hσ hν hq
    exact ⟨hνs, hνs ▸ hz⟩
  · rintro ⟨hνs, hz⟩
    subst hνs
    exact ⟨hz, quad_νstar hlam hκ hδ⟩

/-- The exchange-rate level after the shock: `ē + z(t)` with `ē = m + dm`
(the old level being `m`). -/
def eLevel (m dm ν z0 : ℝ) (t : ℝ) : ℝ := m + dm + gap ν z0 t

/-- The price level after the shock: `p̄ + x(t)`, starting at the old level `m`. -/
def pLevel (m dm ν : ℝ) (t : ℝ) : ℝ := m + dm + gap ν (-dm) t

/-- **Overshooting in equilibrium**: on impact the exchange rate rises by
`dm (1 + 1/(λ νstar)) > dm` while the price level does not move. -/
theorem overshooting {lam κ δ σ m dm : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hdm : 0 < dm) :
    let ν := νstar lam κ δ σ
    pLevel m dm ν 0 = m ∧
      eLevel m dm ν (dm / (lam * ν)) 0 - m = dm * (1 + 1 / (lam * ν)) ∧
      dm < eLevel m dm ν (dm / (lam * ν)) 0 - m := by
  intro ν
  have hν : 0 < ν := νstar_pos hlam hκ hδ hσ
  refine ⟨by simp [pLevel, gap], by simp [eLevel, gap]; field_simp; ring, ?_⟩
  simp only [eLevel, gap, mul_zero, Real.exp_zero, mul_one]
  have : 0 < dm / (lam * ν) := by positivity
  linarith

/-- **The equilibrium path exists**: with `ν = νstar` and `z₀ = dm/(λ νstar)`
both UIP and the goods market hold. -/
theorem equilibrium_exists {lam κ δ σ dm : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hdm : 0 < dm) :
    IsUIP lam (gap (νstar lam κ δ σ) (-dm)) (gap (νstar lam κ δ σ) (dm / (lam * νstar lam κ δ σ))) ∧
      IsGoods lam κ δ σ (gap (νstar lam κ δ σ) (-dm))
        (gap (νstar lam κ δ σ) (dm / (lam * νstar lam κ δ σ))) :=
  (equilibrium_iff hlam hκ hδ hσ (νstar_pos hlam hκ hδ hσ) hdm).2 ⟨rfl, rfl⟩

/-- **After the jump the exchange rate appreciates** monotonically toward its
new long-run level `m + dm`, while the price level rises toward it. -/
theorem appreciates {lam κ δ σ m dm : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hδ : 0 < δ)
    (hσ : 0 ≤ σ) (hdm : 0 < dm) :
    let ν := νstar lam κ δ σ
    StrictAntiOn (eLevel m dm ν (dm / (lam * ν))) (Set.Ici 0) ∧
      Tendsto (eLevel m dm ν (dm / (lam * ν))) atTop (𝓝 (m + dm)) ∧
      StrictMonoOn (pLevel m dm ν) (Set.Ici 0) ∧
      Tendsto (pLevel m dm ν) atTop (𝓝 (m + dm)) := by
  intro ν
  have hν : 0 < ν := νstar_pos hlam hκ hδ hσ
  have hexp : Tendsto (fun t : ℝ => exp (-ν * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => ν * t) atTop atTop := tendsto_id.const_mul_atTop hν
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp this
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hz : 0 < dm / (lam * ν) := by positivity
  refine ⟨fun s _ t _ hst => ?_, ?_, fun s _ t _ hst => ?_, ?_⟩
  · simp only [eLevel, gap]
    have : exp (-ν * t) < exp (-ν * s) := exp_lt_exp.2 (by nlinarith)
    nlinarith
  · have := (hexp.const_mul (dm / (lam * ν))).const_add (m + dm)
    rw [mul_zero, add_zero] at this
    exact this.congr fun t => by simp only [eLevel, gap]
  · simp only [pLevel, gap]
    have : exp (-ν * t) < exp (-ν * s) := exp_lt_exp.2 (by nlinarith)
    nlinarith
  · have := (hexp.const_mul (-dm)).const_add (m + dm)
    rw [mul_zero, add_zero] at this
    exact this.congr fun t => by simp only [pLevel, gap]

end Dornbusch
end Econ

end
