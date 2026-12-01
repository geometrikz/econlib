/-
# Overborrowing and Fisherian amplification

Bianchi (2011), "Overborrowing and Systemic Externalities in the Business
Cycle", AER 101(7); Mendoza (2010); Korinek (2018), "Regulating Capital
Flows to Emerging Markets: An Externality View", JIE; Jeanne and Korinek
(2010).

**Setting.** A small open economy with tradables and nontradables, three
dates, `β = R = 1`, log utility.
* Date 0: the household borrows `d` and consumes `c₀ = y₀ + d` tradables.
* Date 1: it repays `d`, borrows `b` and consumes
  `c₁ = y₁ − d + b` tradables and the nontradable endowment `1`. With
  equal Cobb–Douglas weights the relative price of nontradables is
  `p = c₁` (market clearing). Borrowing is limited by collateral valued
  at market prices: `b ≤ κ (y₁ + p)`, `0 < κ < 1`.
* Date 2: it repays, `c₂ = y₂ − b`.

`IsEq1 d c₁ b p` is a date-1 competitive equilibrium: budget, price,
collateral constraint, and the household's Kuhn–Tucker condition
`1/c₁ ≥ 1/c₂` with equality when the constraint is slack.

**Results.**
* `binding_of_constrained`, `c1_binding`: in a crisis (`c₁ < c₂`) the
  constraint binds and `c₁ = ((1 + κ) y₁ − d)/(1 − κ)`.
* `crisis_iff`, `eq1_of_crisis`, `eq1_unique_of_crisis`: crises occur
  exactly when inherited debt exceeds `d̄`, and then the binding
  equilibrium is the unique date-1 equilibrium. Uniqueness uses `κ < 1`:
  it turns the price-dependent limit into a fixed bound on `b`; with
  `κ ≥ 1` the multiplier below is undefined or negative and uniqueness is
  not guaranteed (compare Schmitt-Grohé and Uribe 2021; not formalized).
* `amplification`: across crisis equilibria one more unit of inherited
  debt lowers consumption and the collateral price `p = c₁` by
  `1/(1 − κ) > 1`, while (`private_effect`) at a given price the
  household's consumption falls one for one.
* `wedge`, `hasDerivAt_W`: the social marginal cost of date-0 debt exceeds
  the private one by `κ/(1 − κ) (1/c₁ − 1/c₂) > 0` (the planner's Euler
  equation is `1/c₀ = 1/c₁ + κ/(1 − κ)(1/c₁ − 1/c₂)`; the wedge times `c₀`
  is the Pigouvian macroprudential tax).
* `overborrowing`: if the competitive date-0 debt `d_CE` (`IsCE0`,
  private Euler equation `1/c₀ = 1/c₁`) leads to a crisis, every larger
  debt level gives strictly lower equilibrium welfare.
* `planner_borrows_less`: a constrained planner (`IsPlannerOpt`, chooses
  `d`, leaves date 1 to the market, maximizes equilibrium welfare over all
  debt levels) borrows strictly less than `d_CE`.

**Deviations.** Deterministic three-period economy; equal Cobb–Douglas
weights, unit nontradable endowment and no nontradables at dates 0 and 2
(adding them changes nothing with log utility); common collateral weight
`κ` on tradable and nontradable income (Bianchi's `κ^T = κ^N`); no date-0
constraint; the planner chooses only `d`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

namespace Econ
namespace Overborrowing

open Real Filter Topology

structure Params where
  κ : ℝ
  y0 : ℝ
  y1 : ℝ
  y2 : ℝ
  hκ : 0 < κ
  hκ1 : κ < 1

namespace Params
variable (P : Params)

/-- Date-1 competitive equilibrium given inherited debt `d`. -/
def IsEq1 (d c1 b p : ℝ) : Prop :=
  0 < c1 ∧ 0 < P.y2 - b ∧ c1 = P.y1 - d + b ∧ p = c1 ∧ b ≤ P.κ * (P.y1 + p) ∧
    1 / (P.y2 - b) ≤ 1 / c1 ∧ (b < P.κ * (P.y1 + p) → 1 / c1 = 1 / (P.y2 - b))

/-- **A crisis means a binding constraint.** -/
theorem binding_of_constrained {d c1 b p : ℝ} (h : P.IsEq1 d c1 b p) (hc : c1 < P.y2 - b) :
    b = P.κ * (P.y1 + p) := by
  obtain ⟨hc1, hc2, -, -, hle, -, hks⟩ := h
  by_contra hne
  have := hks (lt_of_le_of_ne hle hne)
  rw [div_eq_div_iff hc1.ne' hc2.ne', one_mul, one_mul] at this
  linarith

/-- Crisis consumption `c₁ = ((1 + κ) y₁ − d)/(1 − κ)`. -/
def c1b (d : ℝ) : ℝ := ((1 + P.κ) * P.y1 - d) / (1 - P.κ)

/-- Crisis borrowing `b = κ (2 y₁ − d)/(1 − κ)`. -/
def bb (d : ℝ) : ℝ := P.κ * (2 * P.y1 - d) / (1 - P.κ)

theorem c1_binding {d c1 b p : ℝ} (h : P.IsEq1 d c1 b p) (hc : c1 < P.y2 - b) :
    c1 = P.c1b d ∧ b = P.bb d := by
  have hb := P.binding_of_constrained h hc
  obtain ⟨-, -, hbud, hp, -⟩ := h
  have h1 : (1 - P.κ) ≠ 0 := by linarith [P.hκ1]
  unfold c1b bb
  rw [hp] at hb
  constructor
  · rw [eq_div_iff h1]; linear_combination hbud + hb
  · rw [eq_div_iff h1]; linear_combination hb + P.κ * hbud

/-- Crisis threshold: the constraint binds iff inherited debt exceeds
`d̄ = ((1 + 3κ) y₁ − (1 − κ) y₂)/(1 + κ)`. -/
def dbar : ℝ := ((1 + 3 * P.κ) * P.y1 - (1 - P.κ) * P.y2) / (1 + P.κ)

theorem crisis_iff (d : ℝ) : P.c1b d < P.y2 - P.bb d ↔ P.dbar < d := by
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  have hk' : 0 < 1 + P.κ := by linarith [P.hκ]
  unfold c1b bb dbar
  rw [div_lt_iff₀ hk', sub_div' (ne_of_gt hk), div_lt_div_iff_of_pos_right hk]
  constructor <;> intro h <;> linarith

/-- In the crisis region the closed forms are a date-1 equilibrium. -/
theorem eq1_of_crisis {d : ℝ} (h1 : 0 < P.c1b d) (h2 : 0 < P.y2 - P.bb d)
    (hc : P.c1b d < P.y2 - P.bb d) : P.IsEq1 d (P.c1b d) (P.bb d) (P.c1b d) := by
  have hk : (1 - P.κ) ≠ 0 := by linarith [P.hκ1]
  have hbud : P.c1b d = P.y1 - d + P.bb d := by unfold c1b bb; field_simp; ring
  have hcol : P.bb d = P.κ * (P.y1 + P.c1b d) := by unfold c1b bb; field_simp; ring
  refine ⟨h1, h2, hbud, rfl, hcol.le, (one_div_lt_one_div_of_lt h1 hc).le, fun hlt => ?_⟩
  rw [hcol] at hlt; exact absurd hlt (lt_irrefl _)

/-- **Uniqueness in the crisis region** (uses `κ < 1`): above `d̄` every
date-1 equilibrium is the binding one. -/
theorem eq1_unique_of_crisis {d c1 b p : ℝ} (hd : P.dbar < d) (h : P.IsEq1 d c1 b p) :
    c1 = P.c1b d ∧ b = P.bb d := by
  obtain ⟨hc1, hc2, hbud, hp, hle, hkt, hks⟩ := h
  have hle' : c1 ≤ P.y2 - b := by
    rwa [div_le_div_iff₀ hc2 hc1, one_mul, one_mul] at hkt
  rcases lt_or_eq_of_le hle' with hlt | heq
  · exact P.c1_binding ⟨hc1, hc2, hbud, hp, hle, hkt, hks⟩ hlt
  · exfalso
    have hk' : 0 < 1 + P.κ := by linarith [P.hκ]
    unfold dbar at hd
    rw [div_lt_iff₀ hk'] at hd
    rw [hp] at hle
    nlinarith [P.hκ]

/-- **Fisherian amplification** across crisis equilibria: the collateral
price moves with consumption, and one more unit of inherited debt lowers
consumption (and the price of nontradables) by `1/(1 − κ) > 1`. -/
theorem amplification {d d' c1 b p c1' b' p' : ℝ} (h : P.IsEq1 d c1 b p)
    (hc : c1 < P.y2 - b) (h' : P.IsEq1 d' c1' b' p') (hc' : c1' < P.y2 - b') :
    c1' - c1 = -(1 / (1 - P.κ)) * (d' - d) ∧ p' - p = c1' - c1 ∧ 1 < 1 / (1 - P.κ) := by
  have h1 : 0 < 1 - P.κ := by linarith [P.hκ1]
  obtain ⟨e, -⟩ := P.c1_binding h hc
  obtain ⟨e', -⟩ := P.c1_binding h' hc'
  refine ⟨?_, by rw [h.2.2.2.1, h'.2.2.2.1], ?_⟩
  · rw [e, e']; unfold c1b; field_simp; ring
  · rw [lt_div_iff₀ h1]; linarith [P.hκ]

/-- Household's consumption at a *given* price `p̄` when its borrowing
limit `κ (y₁ + p̄)` binds for it (the household's optimum when
`1/(y₁ − d + κ(y₁ + p̄)) > 1/(y₂ − κ(y₁ + p̄))`; that argmax property is not
proved here). -/
def hhC1 (d pbar : ℝ) : ℝ := P.y1 - d + P.κ * (P.y1 + pbar)

/-- **Private (price-taking) effect**: at a given price an extra unit of
debt lowers the household's consumption one for one; the crisis
equilibrium is the fixed point `c₁ = hhC1 d c₁`. -/
theorem private_effect (d d' pbar : ℝ) {c1 b p : ℝ} (h : P.IsEq1 d c1 b p)
    (hc : c1 < P.y2 - b) :
    P.hhC1 d' pbar - P.hhC1 d pbar = -(d' - d) ∧ c1 = P.hhC1 d c1 := by
  refine ⟨by unfold hhC1; ring, ?_⟩
  have hb := P.binding_of_constrained h hc
  obtain ⟨-, -, hbud, hp, -⟩ := h
  unfold hhC1
  calc c1 = P.y1 - d + b := hbud
    _ = P.y1 - d + P.κ * (P.y1 + c1) := by rw [hb, hp]

/-- Social welfare as a function of date-0 debt in the crisis regime. -/
def W (d : ℝ) : ℝ := log (P.y0 + d) + log (P.c1b d) + log (P.y2 - P.bb d)

/-- Social marginal value of date-0 debt in the crisis regime. -/
def Wprime (d : ℝ) : ℝ :=
  1 / (P.y0 + d) - 1 / ((1 - P.κ) * P.c1b d) + P.κ / ((1 - P.κ) * (P.y2 - P.bb d))

/-- **The wedge**: social minus private marginal cost of date-0 debt is
`κ/(1 − κ) (1/c₁ − 1/c₂)`. -/
theorem wedge (d : ℝ) (hc1 : 0 < P.c1b d) (hc2 : 0 < P.y2 - P.bb d) :
    (1 / ((1 - P.κ) * P.c1b d) - P.κ / ((1 - P.κ) * (P.y2 - P.bb d))) - 1 / P.c1b d =
      P.κ / (1 - P.κ) * (1 / P.c1b d - 1 / (P.y2 - P.bb d)) := by
  have h1 : (1 - P.κ) ≠ 0 := by linarith [P.hκ1]
  field_simp
  ring

/-- Concavity bound: `W d ≤ W d₀ + W'(d₀)(d − d₀)` in the crisis regime. -/
theorem W_le_tangent {d0 d : ℝ} (h0 : 0 < P.y0 + d0) (h1 : 0 < P.c1b d0)
    (h2 : 0 < P.y2 - P.bb d0) (h0' : 0 < P.y0 + d) (h1' : 0 < P.c1b d)
    (h2' : 0 < P.y2 - P.bb d) :
    P.W d ≤ P.W d0 + P.Wprime d0 * (d - d0) := by
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  have key : ∀ x x0 : ℝ, 0 < x → 0 < x0 → log x ≤ log x0 + (x - x0) / x0 := by
    intro x x0 hx hx0
    have := log_le_sub_one_of_pos (div_pos hx hx0)
    rw [log_div hx.ne' hx0.ne'] at this
    have e : x / x0 - 1 = (x - x0) / x0 := by field_simp
    linarith
  have a := key _ _ h0' h0
  have b := key _ _ h1' h1
  have c := key _ _ h2' h2
  have eb : (P.c1b d - P.c1b d0) / P.c1b d0 = -(1 / ((1 - P.κ) * P.c1b d0)) * (d - d0) := by
    unfold c1b at *; field_simp; ring
  have ec : (P.y2 - P.bb d - (P.y2 - P.bb d0)) / (P.y2 - P.bb d0) =
      P.κ / ((1 - P.κ) * (P.y2 - P.bb d0)) * (d - d0) := by
    unfold bb; field_simp; ring
  have ea : (P.y0 + d - (P.y0 + d0)) / (P.y0 + d0) = 1 / (P.y0 + d0) * (d - d0) := by
    field_simp; ring
  unfold W Wprime
  rw [ea] at a; rw [eb] at b; rw [ec] at c
  nlinarith

/-- `Wprime` is the derivative of crisis-regime welfare `W` (which is
equilibrium welfare above `d̄` by `eq1_of_crisis`, `eq1_unique_of_crisis`). -/
theorem hasDerivAt_W {d : ℝ} (h0 : 0 < P.y0 + d) (h1 : 0 < P.c1b d)
    (h2 : 0 < P.y2 - P.bb d) : HasDerivAt P.W (P.Wprime d) d := by
  have hk : (1 - P.κ) ≠ 0 := by linarith [P.hκ1]
  have d0 : HasDerivAt (fun d => P.y0 + d) 1 d := (hasDerivAt_id d).const_add _
  have d1 : HasDerivAt P.c1b (-(1 / (1 - P.κ))) d := by
    have := ((hasDerivAt_id d).const_sub ((1 + P.κ) * P.y1)).div_const (1 - P.κ)
    have hf : P.c1b = fun x => ((1 + P.κ) * P.y1 - id x) / (1 - P.κ) := by funext x; rfl
    rw [hf]; exact this.congr_deriv (by ring)
  have d2 : HasDerivAt (fun d => P.y2 - P.bb d) (P.κ / (1 - P.κ)) d := by
    have := (((hasDerivAt_id d).const_sub (2 * P.y1)).const_mul P.κ).div_const (1 - P.κ)
    have := this.const_sub P.y2
    show HasDerivAt (fun x => P.y2 - P.κ * (2 * P.y1 - id x) / (1 - P.κ)) _ d
    exact this.congr_deriv (by ring)
  have := ((d0.log h0.ne').add (d1.log h1.ne')).add (d2.log h2.ne')
  unfold W Wprime
  convert this using 1
  field_simp
  ring

/-- Equilibrium welfare of date-0 debt `d` with date-1 equilibrium `(c₁, b)`. -/
def welfare (d c1 b : ℝ) : ℝ := log (P.y0 + d) + log c1 + log (P.y2 - b)

/-- Competitive date-0 equilibrium: price-taking households equate
`1/c₀ = 1/c₁` (the date-1 price and borrowing limit are taken as given),
and date 1 is in equilibrium. -/
def IsCE0 (d c1 b p : ℝ) : Prop :=
  0 < P.y0 + d ∧ P.IsEq1 d c1 b p ∧ 1 / (P.y0 + d) = 1 / c1

/-- Constrained planner: chooses `d` (date 1 left to the market) to
maximize equilibrium welfare. -/
def IsPlannerOpt (d c1 b p : ℝ) : Prop :=
  0 < P.y0 + d ∧ P.IsEq1 d c1 b p ∧
    ∀ d' c1' b' p', 0 < P.y0 + d' → P.IsEq1 d' c1' b' p' →
      P.welfare d' c1' b' ≤ P.welfare d c1 b

/-- **Overborrowing (welfare)**: if the competitive debt `d_CE` leads to a
crisis, every larger debt level gives strictly lower equilibrium welfare,
and the planner's marginal value of debt at `d_CE` is negative. -/
theorem overborrowing {dCE c1 b p : ℝ} (hCE : P.IsCE0 dCE c1 b p) (hcr : c1 < P.y2 - b) :
    P.Wprime dCE < 0 ∧ P.welfare dCE c1 b = P.W dCE ∧
      ∀ d c1' b' p', dCE < d → 0 < P.y0 + d → P.IsEq1 d c1' b' p' →
        P.welfare d c1' b' < P.welfare dCE c1 b := by
  obtain ⟨h0, heq, heuler⟩ := hCE
  obtain ⟨e1, e2⟩ := P.c1_binding heq hcr
  have h1 : 0 < P.c1b dCE := e1 ▸ heq.1
  have h2 : 0 < P.y2 - P.bb dCE := e2 ▸ heq.2.1
  have hcrisis : P.c1b dCE < P.y2 - P.bb dCE := by rw [← e1, ← e2]; exact hcr
  have hdbar : P.dbar < dCE := (P.crisis_iff dCE).mp hcrisis
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  have hneg : P.Wprime dCE < 0 := by
    have hw := P.wedge dCE h1 h2
    have : 1 / (P.y2 - P.bb dCE) < 1 / P.c1b dCE := one_div_lt_one_div_of_lt h1 hcrisis
    have hpos : 0 < P.κ / (1 - P.κ) * (1 / P.c1b dCE - 1 / (P.y2 - P.bb dCE)) :=
      mul_pos (div_pos P.hκ hk) (by linarith)
    unfold Wprime
    rw [← e1, heuler, e1]
    linarith
  have hW : P.welfare dCE c1 b = P.W dCE := by unfold welfare W; rw [e1, e2]
  refine ⟨hneg, hW, fun d c1' b' p' hd h0' heq' => ?_⟩
  obtain ⟨f1, f2⟩ := P.eq1_unique_of_crisis (hdbar.trans hd) heq'
  have h1' : 0 < P.c1b d := f1 ▸ heq'.1
  have h2' : 0 < P.y2 - P.bb d := f2 ▸ heq'.2.1
  have := P.W_le_tangent h0 h1 h2 h0' h1' h2'
  have : P.Wprime dCE * (d - dCE) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
  have hW' : P.welfare d c1' b' = P.W d := by unfold welfare W; rw [f1, f2]
  rw [hW', hW]
  linarith

/-- **The planner borrows strictly less** than the competitive economy. -/
theorem planner_borrows_less {dCE c1 b p dSP c1s bs ps : ℝ} (hCE : P.IsCE0 dCE c1 b p)
    (hcr : c1 < P.y2 - b) (hSP : P.IsPlannerOpt dSP c1s bs ps) : dSP < dCE := by
  obtain ⟨hneg, hW, hlarger⟩ := P.overborrowing hCE hcr
  obtain ⟨h0, heq, heuler⟩ := hCE
  obtain ⟨e1, e2⟩ := P.c1_binding heq hcr
  have h1 : 0 < P.c1b dCE := e1 ▸ heq.1
  have h2 : 0 < P.y2 - P.bb dCE := e2 ▸ heq.2.1
  have hcrisis : P.c1b dCE < P.y2 - P.bb dCE := by rw [← e1, ← e2]; exact hcr
  have hdbar : P.dbar < dCE := (P.crisis_iff dCE).mp hcrisis
  obtain ⟨hs0, hseq, hsopt⟩ := hSP
  rcases lt_trichotomy dSP dCE with hlt | heq' | hgt
  · exact hlt
  · exfalso
    -- just below `d_CE` welfare is strictly higher
    have hd := P.hasDerivAt_W h0 h1 h2
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hev : ∀ᶠ d in 𝓝[<] dCE, slope P.W dCE d < 0 :=
      (hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))).eventually
        (gt_mem_nhds hneg)
    have hc0 : ∀ᶠ d in 𝓝[<] dCE, 0 < P.y0 + d ∧ 0 < P.c1b d ∧ 0 < P.y2 - P.bb d ∧ P.dbar < d := by
      have hcont : Continuous (fun d => (P.y0 + d, P.c1b d, P.y2 - P.bb d, d)) := by
        unfold c1b bb; fun_prop
      have hopen : IsOpen {q : ℝ × ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ P.dbar < q.2.2.2} := by
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
          ((isOpen_lt continuous_const
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
          (isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      exact nhdsWithin_le_nhds ((hcont.continuousAt).preimage_mem_nhds
        (hopen.mem_nhds ⟨h0, h1, h2, hdbar⟩))
    obtain ⟨d, ⟨hds, hp0, hp1, hp2, hpd⟩, hlt⟩ :=
      ((hev.and hc0).and (self_mem_nhdsWithin : Set.Iio dCE ∈ 𝓝[<] dCE)).exists
    have hWgt : P.W dCE < P.W d := by
      rw [slope_def_field] at hds
      have hneg' : d - dCE < 0 := by linarith [show d < dCE from hlt]
      have := (div_neg_iff.mp hds)
      rcases this with ⟨a, b⟩ | ⟨a, b⟩
      · linarith
      · linarith
    have hcr' : P.c1b d < P.y2 - P.bb d := (P.crisis_iff d).mpr hpd
    have heqd := P.eq1_of_crisis hp1 hp2 hcr'
    have := hsopt d _ _ _ hp0 heqd
    have hWs : P.welfare dSP c1s bs = P.W dCE := by
      subst heq'
      obtain ⟨f1, f2⟩ := P.eq1_unique_of_crisis hdbar hseq
      unfold welfare W; rw [f1, f2]
    have hWd : P.welfare d (P.c1b d) (P.bb d) = P.W d := rfl
    linarith
  · exfalso
    have := hlarger dSP c1s bs ps hgt hs0 hseq
    have := hsopt dCE c1 b p h0 heq
    linarith

/-- The crisis regime is non-empty: a date-1 equilibrium with a binding
constraint exists (e.g. `κ = 1/2`, `y₁ = 1`, `y₂ = 10`, `d = 1`). -/
example : ∃ (P : Params) (d c1 b p : ℝ), P.IsEq1 d c1 b p ∧ c1 < P.y2 - b := by
  refine ⟨⟨1 / 2, 1, 1, 10, by norm_num, by norm_num⟩, 1, 1, 1, 1, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, ?_⟩
    intro h; norm_num at h
  · norm_num

/-- The hypotheses of `overborrowing` hold together: `κ = 1/2`,
`y₀ = y₁ = 1`, `y₂ = 10`, `d_CE = 2/3`, `c₀ = c₁ = 5/3`, `b = 4/3`. -/
example : ∃ (P : Params) (d c1 b p : ℝ), P.IsCE0 d c1 b p ∧ c1 < P.y2 - b := by
  refine ⟨⟨1 / 2, 1, 1, 10, by norm_num, by norm_num⟩, 2 / 3, 5 / 3, 4 / 3, 5 / 3, ⟨by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, ?_⟩, by norm_num⟩,
    by norm_num⟩
  intro h; norm_num at h

/-- **Non-vacuity of `planner_borrows_less`**: with `κ = 1/2`, `y₀ = 8/5`,
`y₁ = 1`, `y₂ = 26`, the competitive debt is `d_CE = 7/15` (a crisis) and
the planner's optimum is `d_SP = 0`. -/
theorem planner_example :
    ∃ (P : Params) (dCE c1 b p dSP c1s bs ps : ℝ),
      P.IsCE0 dCE c1 b p ∧ c1 < P.y2 - b ∧ P.IsPlannerOpt dSP c1s bs ps ∧ dSP < dCE := by
  let P : Params := ⟨1 / 2, 8 / 5, 1, 26, by norm_num, by norm_num⟩
  have hc1 : ∀ d, P.c1b d = (3 / 2 - d) / (1 / 2) := fun d => by simp only [c1b, P]; norm_num
  have hbb : ∀ d, P.bb d = 1 / 2 * (2 - d) / (1 / 2) := fun d => by simp only [bb, P]; norm_num
  have hdbar : P.dbar = -7 := by simp only [dbar, P]; norm_num
  have hcr0 : P.c1b 0 < P.y2 - P.bb 0 := by rw [hc1, hbb]; simp only [P]; norm_num
  have heq0 := P.eq1_of_crisis (by rw [hc1]; norm_num) (by rw [hbb]; simp only [P]; norm_num) hcr0
  have hSP : P.IsPlannerOpt 0 (P.c1b 0) (P.bb 0) (P.c1b 0) := by
    refine ⟨by simp only [P]; norm_num, heq0, fun d c1' b' p' h0' heq' => ?_⟩
    have hd : P.dbar < d := by rw [hdbar]; simp only [P] at h0'; linarith
    obtain ⟨f1, f2⟩ := P.eq1_unique_of_crisis hd heq'
    have h1' : 0 < P.c1b d := f1 ▸ heq'.1
    have h2' : 0 < P.y2 - P.bb d := f2 ▸ heq'.2.1
    have ht := P.W_le_tangent (d0 := 0) (by simp only [P]; norm_num) (by rw [hc1]; norm_num)
      (by rw [hbb]; simp only [P]; norm_num) h0' h1' h2'
    have hW0 : P.Wprime 0 = 0 := by
      simp only [Wprime, hc1, hbb]; simp only [P]; norm_num
    rw [hW0, zero_mul, add_zero] at ht
    have e1 : P.welfare d c1' b' = P.W d := by unfold welfare W; rw [f1, f2]
    have e2 : P.welfare 0 (P.c1b 0) (P.bb 0) = P.W 0 := rfl
    rw [e1, e2]; exact ht
  have hcrCE : P.c1b (7 / 15) < P.y2 - P.bb (7 / 15) := by
    rw [hc1, hbb]; simp only [P]; norm_num
  have heqCE := P.eq1_of_crisis (by rw [hc1]; norm_num) (by rw [hbb]; simp only [P]; norm_num)
    hcrCE
  refine ⟨P, 7 / 15, P.c1b (7 / 15), P.bb (7 / 15), P.c1b (7 / 15), 0, P.c1b 0, P.bb 0,
    P.c1b 0, ⟨by simp only [P]; norm_num, heqCE, ?_⟩, hcrCE, hSP, by norm_num⟩
  rw [hc1]; simp only [P]; norm_num

end Params
end Overborrowing
end Econ

end
