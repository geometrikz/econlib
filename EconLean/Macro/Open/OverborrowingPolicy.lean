/-
# Overborrowing: when the market is efficient, and the macroprudential tax

Bianchi (2011), "Overborrowing and Systemic Externalities in the Business
Cycle", AER (the constrained-efficient allocation and its decentralization
with a tax on debt); Jeanne and Korinek (2010), "Excessive Volatility in
Capital Flows: A Pigouvian Taxation Approach", AER P&P; Korinek (2018);
Dávila and Korinek (2018), "Pecuniary Externalities in Economies with
Financial Frictions", ReStud (collateral externalities). The planner here is
of the Jeanne–Korinek type: it chooses only date-0 debt `d`, while Bianchi's
planner chooses borrowing every period.

This module completes `Macro/Open/Overborrowing.lean` (same three-date
economy, `IsEq1`, `IsCE0`, `IsPlannerOpt`). That file shows the competitive
economy overborrows whenever its debt leads to a crisis.

**Results.**
* `slack_ce_isPlannerOpt`, **the converse**: if the competitive debt leads
  to no crisis at date 1 (`c₁ = c₂`, i.e. a zero shadow value of collateral,
  which includes the knife-edge `d = d̄`), the competitive allocation solves
  the constrained planner's problem. In fact it is the first best, since it
  equalizes consumption across dates. The pecuniary externality only matters
  when collateral has positive shadow value.
* `isPlannerOpt_iff_no_crisis`: so a competitive date-0 equilibrium is
  constrained efficient **iff** it does not lead to a crisis.
* `c1_eq_min`: in every date-1 equilibrium `c₁ = min(c₁ᵇ(d), (y₁ + y₂ − d)/2)`,
  so date-1 equilibrium is unique and `c₁` is strictly decreasing in `d`.
* `planner_isCE0Tax` and `tax_decentralizes`, **the macroprudential tax**:
  a constrained-optimal debt level that leads to a crisis is a competitive
  equilibrium with the constant tax rate `τ* = κ/(1 − κ) (1 − c₁/c₂) > 0` on
  debt, evaluated at the planner's allocation (a number, not a rule
  `τ(c₁, c₂)`). The household's Euler equation becomes
  `1/c₀ = (1 + τ*)/c₁`. By `taxed_eq_unique`, the taxed economy has no other
  equilibrium, so the tax implements the planner's allocation uniquely.
  Timing: the tax `τ d` is paid at date 1 together with repayment and rebated
  lump sum at date 1, so the budgets `c₀ = y₀ + d` and `c₁ = y₁ − d + b` are
  unchanged; date-1 borrowing `b` is untaxed, since the planner leaves date 1
  to the market. Equivalently, a tax `τ'` on date-0 borrowing proceeds,
  `(1 − τ')/c₀ = 1/c₁`, with `τ' = τ*/(1 + τ*)`; this is the "wedge times
  `c₀`" form of `Overborrowing.lean`.
* `slack_example`, `tax_example`: non-vacuity. One economy has a no-crisis
  competitive equilibrium (`κ = 1/2`, `y = (1, 1, 1)`, `d = 0`). In the
  example of `Overborrowing.planner_example` (`d_SP = 0`, `c₁ = 3`,
  `c₂ = 24`) the planner's optimum is decentralized by `τ* = 7/8`
  (equivalently `τ' = 7/15` on borrowing proceeds).

**Deviations.** As in `Overborrowing.lean`. The tax result is stated for an
interior optimum in the crisis region; at the boundary `d = d̄` welfare has a
kink and the planner's condition is an inequality (not formalized). The
complementary fact that a planner optimum without a crisis is an untaxed
competitive equilibrium is not formalized.
-/
module

public import EconLean.Macro.Open.Overborrowing

@[expose] public section

noncomputable section

namespace Econ
namespace Overborrowing

open Real Filter Topology

namespace Params
variable (P : Params)

theorem ob_log_le_tangent {x x0 : ℝ} (hx : 0 < x) (hx0 : 0 < x0) :
    log x ≤ log x0 + (x - x0) / x0 := by
  have := log_le_sub_one_of_pos (div_pos hx hx0)
  rw [log_div hx.ne' hx0.ne'] at this
  have e : x / x0 - 1 = (x - x0) / x0 := by field_simp
  linarith

/-- `log x + log y ≤ 2 log ((x + y)/2)`. -/
theorem ob_log_add_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x + log y ≤ 2 * log ((x + y) / 2) := by
  rw [← log_mul hx.ne' hy.ne']
  calc log (x * y) ≤ log (((x + y) / 2) ^ 2) :=
        log_le_log (by positivity) (by nlinarith [sq_nonneg (x - y)])
    _ = 2 * log ((x + y) / 2) := by rw [Real.log_pow]; norm_num

/-- **A slack competitive equilibrium is constrained efficient.** If the
competitive date-0 debt does not lead to a crisis at date 1, no other debt
level gives higher equilibrium welfare. -/
theorem slack_ce_isPlannerOpt {d c1 b p : ℝ} (hCE : P.IsCE0 d c1 b p)
    (hnc : ¬c1 < P.y2 - b) : P.IsPlannerOpt d c1 b p := by
  obtain ⟨h0, heq, heul⟩ := hCE
  refine ⟨h0, heq, fun d' c1' b' p' h0' heq' => ?_⟩
  obtain ⟨hc1, hc2, hbud, -, -, hkt, -⟩ := heq
  have hle : c1 ≤ P.y2 - b := by rwa [div_le_div_iff₀ hc2 hc1, one_mul, one_mul] at hkt
  have hc2eq : P.y2 - b = c1 := le_antisymm (not_lt.mp hnc) hle
  have hc0 : P.y0 + d = c1 := by
    rw [div_eq_div_iff h0.ne' hc1.ne', one_mul, one_mul] at heul; linarith
  obtain ⟨hc1', hc2', hbud', -⟩ := heq'
  have hsum : (c1' + (P.y2 - b')) / 2 = c1 - (d' - d) / 2 := by linarith
  have hS : 0 < (c1' + (P.y2 - b')) / 2 := by positivity
  have a := ob_log_le_tangent h0' h0
  have bnd := ob_log_add_log_le hc1' hc2'
  have c := ob_log_le_tangent hS hc1
  rw [hsum] at c bnd
  unfold welfare
  rw [hc2eq, hc0]
  rw [hc0] at a
  have e1 : (P.y0 + d' - c1) / c1 = (d' - d) / c1 := by
    congr 1; linarith
  have e2 : (c1 - (d' - d) / 2 - c1) / c1 = -((d' - d) / (2 * c1)) := by
    field_simp; ring
  rw [e1] at a
  rw [e2] at c
  have e3 : (d' - d) / c1 = 2 * ((d' - d) / (2 * c1)) := by field_simp
  nlinarith

/-- **Constrained efficiency iff no crisis.** A competitive date-0
equilibrium solves the constrained planner's problem exactly when it does not
lead to a crisis. -/
theorem isPlannerOpt_iff_no_crisis {d c1 b p : ℝ} (hCE : P.IsCE0 d c1 b p) :
    P.IsPlannerOpt d c1 b p ↔ ¬c1 < P.y2 - b := by
  constructor
  · intro hSP hcr
    exact lt_irrefl _ (P.planner_borrows_less hCE hcr hSP)
  · exact P.slack_ce_isPlannerOpt hCE

/-- The **macroprudential tax rate** on debt: `τ* = κ/(1 − κ) (1 − c₁/c₂)`. -/
def tauStar (c1 c2 : ℝ) : ℝ := P.κ / (1 - P.κ) * (1 - c1 / c2)

/-- A **competitive date-0 equilibrium with a tax `τ` on debt**: the tax
`τ d` is paid at date 1 and rebated lump sum at date 1, so the budgets in
`IsEq1` and `c₀ = y₀ + d` are unchanged, and the household's Euler equation
is `1/c₀ = (1 + τ)/c₁`. -/
def IsCE0Tax (τ d c1 b p : ℝ) : Prop :=
  0 < P.y0 + d ∧ P.IsEq1 d c1 b p ∧ 1 / (P.y0 + d) = (1 + τ) / c1

theorem continuous_c1b : Continuous P.c1b := by unfold c1b; fun_prop

theorem continuous_bb : Continuous P.bb := by unfold bb; fun_prop

/-- **Decentralizing the planner with a tax on debt.** If `d` is
constrained-optimal and leads to a crisis, the planner's allocation is a
competitive equilibrium with the debt tax `τ* = κ/(1 − κ)(1 − c₁/c₂) > 0`. -/
theorem planner_isCE0Tax {d c1 b p : ℝ} (hSP : P.IsPlannerOpt d c1 b p)
    (hcr : c1 < P.y2 - b) :
    P.IsCE0Tax (P.tauStar c1 (P.y2 - b)) d c1 b p ∧ 0 < P.tauStar c1 (P.y2 - b) := by
  obtain ⟨h0, heq, hopt⟩ := hSP
  obtain ⟨e1, e2⟩ := P.c1_binding heq hcr
  have h1 : 0 < P.c1b d := e1 ▸ heq.1
  have h2 : 0 < P.y2 - P.bb d := e2 ▸ heq.2.1
  have hcrisis : P.c1b d < P.y2 - P.bb d := by rw [← e1, ← e2]; exact hcr
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  have hc1c : Continuous P.c1b := P.continuous_c1b
  have hc2c : Continuous fun x => P.y2 - P.bb x := continuous_const.sub P.continuous_bb
  have ev0 : ∀ᶠ x in 𝓝 d, 0 < P.y0 + x :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds h0) |>.mono
      fun x hx => hx
  have ev1 : ∀ᶠ x in 𝓝 d, 0 < P.c1b x := hc1c.continuousAt.eventually (lt_mem_nhds h1)
  have ev2 : ∀ᶠ x in 𝓝 d, 0 < P.y2 - P.bb x := hc2c.continuousAt.eventually (lt_mem_nhds h2)
  have ev3 : ∀ᶠ x in 𝓝 d, P.c1b x < P.y2 - P.bb x :=
    (hc1c.tendsto d).eventually_lt (hc2c.tendsto d) hcrisis
  have hmax : IsLocalMax P.W d := by
    filter_upwards [ev0, ev1, ev2, ev3] with x hx0 hx1 hx2 hx3
    have := hopt x _ _ _ hx0 (P.eq1_of_crisis hx1 hx2 hx3)
    have hWd : P.welfare d c1 b = P.W d := by unfold welfare W; rw [e1, e2]
    rw [hWd] at this
    exact this
  have hzero := hmax.hasDerivAt_eq_zero (P.hasDerivAt_W h0 h1 h2)
  refine ⟨⟨h0, heq, ?_⟩, ?_⟩
  · unfold Wprime at hzero
    unfold tauStar
    rw [e1, e2]
    have hk' : 1 - P.κ ≠ 0 := hk.ne'
    have hz : 1 / (P.y0 + d) = 1 / ((1 - P.κ) * P.c1b d) - P.κ / ((1 - P.κ) * (P.y2 - P.bb d)) := by
      linarith
    rw [hz]
    field_simp
    ring
  · unfold tauStar
    have : 0 < 1 - c1 / (P.y2 - b) := by
      rw [sub_pos, div_lt_one (heq.2.1)]; exact hcr
    exact mul_pos (div_pos P.hκ hk) this

/-- **Date-1 consumption is pinned down by debt**: in every date-1
equilibrium, `c₁ = min(c₁ᵇ(d), (y₁ + y₂ − d)/2)`. -/
theorem c1_eq_min {d c1 b p : ℝ} (h : P.IsEq1 d c1 b p) :
    c1 = min (P.c1b d) ((P.y1 + P.y2 - d) / 2) := by
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  have hfull := h
  obtain ⟨hc1, hc2, hbud, hp, hle, hkt, -⟩ := h
  have h1 : c1 ≤ P.c1b d := by
    unfold c1b; rw [le_div_iff₀ hk]; rw [hp] at hle; nlinarith
  have hc12 : c1 ≤ P.y2 - b := by rwa [div_le_div_iff₀ hc2 hc1, one_mul, one_mul] at hkt
  have h2 : c1 ≤ (P.y1 + P.y2 - d) / 2 := by linarith
  apply le_antisymm (le_min h1 h2)
  rcases lt_or_eq_of_le hc12 with hlt | heq
  · rw [(P.c1_binding hfull hlt).1]
    exact min_le_left _ _
  · exact (min_le_right _ _).trans (by linarith)

theorem c1_strictAnti {d d' c1 b p c1' b' p' : ℝ} (h : P.IsEq1 d c1 b p)
    (h' : P.IsEq1 d' c1' b' p') (hd : d < d') : c1' < c1 := by
  have hk : 0 < 1 - P.κ := by linarith [P.hκ1]
  rw [P.c1_eq_min h, P.c1_eq_min h']
  have ha : P.c1b d' < P.c1b d := by
    unfold c1b; exact div_lt_div_of_pos_right (by linarith) hk
  refine lt_min ((min_le_left _ _).trans_lt ha) ((min_le_right _ _).trans_lt (by linarith))

/-- **The taxed equilibrium is unique**: for a fixed tax rate `τ > −1`, two
taxed competitive equilibria have the same debt and allocation. -/
theorem taxed_eq_unique {τ d c1 b p d' c1' b' p' : ℝ} (hτ : -1 < τ)
    (h : P.IsCE0Tax τ d c1 b p) (h' : P.IsCE0Tax τ d' c1' b' p') :
    d = d' ∧ c1 = c1' ∧ b = b' ∧ p = p' := by
  obtain ⟨h0, heq, heul⟩ := h
  obtain ⟨h0', heq', heul'⟩ := h'
  have hτ1 : 0 < 1 + τ := by linarith
  have key : ∀ {x x' cx cx' bx bx' px px' : ℝ}, 0 < P.y0 + x → P.IsEq1 x cx bx px →
      1 / (P.y0 + x) = (1 + τ) / cx → P.IsEq1 x' cx' bx' px' →
      1 / (P.y0 + x') = (1 + τ) / cx' → ¬x < x' := by
    intro x x' cx cx' bx bx' px px' hx0 hx hux hx' hux' hlt
    have hc := P.c1_strictAnti hx hx' hlt
    have h1 : 1 / (P.y0 + x') < 1 / (P.y0 + x) :=
      one_div_lt_one_div_of_lt hx0 (by linarith)
    have h2 : (1 + τ) / cx < (1 + τ) / cx' := div_lt_div_of_pos_left hτ1 hx'.1 hc
    linarith
  have hdd : d = d' := le_antisymm (not_lt.mp (key h0' heq' heul' heq heul))
    (not_lt.mp (key h0 heq heul heq' heul'))
  subst hdd
  have hc : c1 = c1' := by rw [P.c1_eq_min heq, P.c1_eq_min heq']
  obtain ⟨-, -, hb, hp, -⟩ := heq
  obtain ⟨-, -, hb', hp', -⟩ := heq'
  exact ⟨rfl, hc, by linarith, by rw [hp, hp', hc]⟩

/-- **The tax implements the planner's allocation uniquely**: if `d` is
constrained-optimal and leads to a crisis, every competitive equilibrium with
the debt tax `τ*` (evaluated at the planner's allocation) is the planner's
allocation. -/
theorem tax_decentralizes {d c1 b p : ℝ} (hSP : P.IsPlannerOpt d c1 b p) (hcr : c1 < P.y2 - b)
    {d' c1' b' p' : ℝ} (h' : P.IsCE0Tax (P.tauStar c1 (P.y2 - b)) d' c1' b' p') :
    d' = d ∧ c1' = c1 ∧ b' = b ∧ p' = p := by
  obtain ⟨hT, hpos⟩ := P.planner_isCE0Tax hSP hcr
  obtain ⟨e1, e2, e3, e4⟩ := P.taxed_eq_unique (by linarith) hT h'
  exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩

/-- **Non-vacuity of the converse**: with `κ = 1/2` and `y₀ = y₁ = y₂ = 1`, the
competitive economy borrows `d = 0`, the constraint is slack, and the
competitive allocation is constrained efficient. -/
theorem slack_example :
    ∃ (P : Params) (d c1 b p : ℝ), P.IsCE0 d c1 b p ∧ ¬c1 < P.y2 - b ∧ P.IsPlannerOpt d c1 b p := by
  let P : Params := ⟨1 / 2, 1, 1, 1, by norm_num, by norm_num⟩
  have hCE : P.IsCE0 0 1 0 1 := by
    refine ⟨by simp only [P]; norm_num, ⟨by norm_num, by simp only [P]; norm_num,
      by simp only [P]; norm_num, rfl, by simp only [P]; norm_num, by simp only [P]; norm_num,
      fun _ => by simp only [P]; norm_num⟩, by simp only [P]; norm_num⟩
  have hnc : ¬(1 : ℝ) < P.y2 - 0 := by simp only [P]; norm_num
  exact ⟨P, 0, 1, 0, 1, hCE, hnc, P.slack_ce_isPlannerOpt hCE hnc⟩

/-- **Non-vacuity of the tax result**: in the example of
`Overborrowing.planner_example` (`κ = 1/2`,
`y₀ = 8/5`, `y₁ = 1`, `y₂ = 26`) the planner's debt `d = 0` leads to a
crisis (`c₁ = 3 < c₂ = 24`) and is decentralized by `τ* = 7/8`. -/
theorem tax_example :
    ∃ (P : Params) (c1 b p : ℝ), P.IsPlannerOpt 0 c1 b p ∧ c1 < P.y2 - b ∧
      P.tauStar c1 (P.y2 - b) = 7 / 8 ∧ P.IsCE0Tax (7 / 8) 0 c1 b p := by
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
  have htau : P.tauStar (P.c1b 0) (P.y2 - P.bb 0) = 7 / 8 := by
    simp only [tauStar, hc1, hbb]; simp only [P]; norm_num
  obtain ⟨hT, -⟩ := P.planner_isCE0Tax hSP hcr0
  rw [htau] at hT
  exact ⟨P, P.c1b 0, P.bb 0, P.c1b 0, hSP, hcr0, htau, hT⟩

end Params
end Overborrowing
end Econ
