/-
# Hulten's theorem with markups: misallocation and sales versus cost weights (bridge B9)

Hulten (1978), "Growth Accounting with Intermediate Inputs", REStud;
Baqaee and Farhi (2020), "Productivity and Misallocation in General
Equilibrium", QJE; misallocation from markup dispersion in the spirit of
Hsieh and Klenow (2009), "Misallocation and Manufacturing TFP in China and
India", QJE. Builds on the efficient Cobb–Douglas economies
of `Macro/Hulten.lean` (`logYEff_eq`, `logY_eq_log_output`, `vLogY_eq` identify
the objects here with that module's outputs).

Hulten's theorem (the elasticity of aggregate output to a sector's
productivity equals its sales share) is a statement about **efficient**
economies. Markups change the micro-to-macro mapping in two distinct ways,
one in each economy below.

**Horizontal economy: misallocation.** Sectors `x_i = A_i l_i` (labour
supply 1, wage 1) feed a Cobb–Douglas final good `Y = Π x_i^{a_i}`
(`a_i > 0`, `Σ a_i = 1`). Sector `i` charges markup `μ_i > 0`:
`p_i = μ_i / A_i`. `IsHEq`: final spending on good `i`, valued at the
marked-up price, is `a_i E`, and labour clears. `isHEq_labor`: the equilibrium
labour allocation is `l_i = (a_i/μ_i) / Σ_j a_j/μ_j` (`labor`), and
`labor_isHEq`: it is an equilibrium.
* `salesShare_eq`: sales shares equal `a_i`.
* `hulten_markups`: `log Y(A') − log Y(A) = Σ a_i (log A'_i − log A_i)`
  exactly, for any productivity change: with fixed markups Hulten's theorem
  holds here (with no intermediate inputs, sales and cost weights coincide).
* `logY_sub_efficient`, `misallocation_le`, `misallocation_eq_iff`: the
  **level** of output is below the efficient level by the allocative
  efficiency loss `Σ a_i log(l_i / a_i) ≤ 0`, with equality iff all
  markups are equal.

**Vertical economy: profits in GDP, no misallocation.** A competitive
upstream sector `x₁ = A₁ l₁` sells to a downstream producer
`Y = A₂ l₂^{1−ω} x₁^ω` (`0 < ω < 1`) charging markup `μ > 0` over unit cost.
`IsVEq`: Cobb–Douglas cost shares (`l₂ = (1 − ω) C`, `p₁ x₁ = ω C`, `C` the
downstream cost), competitive upstream pricing and labour clearing.
`isVEq_labor`: then `l₁ = ω`, `l₂ = 1 − ω` and `C = 1`, independent of `μ`, so
the allocation is the planner's (`vLogY_eq`): there is no misallocation.
`IsVEqGDP` adds markup pricing (revenue `P Y = μ C`); `vEq_shares` derives
from it that nominal GDP is `μ`, the upstream sales share is `ω / μ` and the
downstream cost share of the upstream input is `ω`; `vEq_exists` gives an
equilibrium. The closed forms `vSales1`, `vGDP` below equal these
equilibrium values (`vEq_closed_forms`).
* `vSalesShare1`: upstream sales over GDP (`μ C`, wages plus profits) are
  `ω / μ`; `vCostShare1`: the downstream cost share of the upstream input,
  Baqaee–Farhi's cost-based Domar weight here, is `ω`.
* `vHulten`: scaling `A₁` by `eᵗ` raises `log Y` by exactly `ω t`;
  `vHulten2`: scaling `A₂` raises it by `t`, the downstream sales share `1`.
* `vElasticity_eq_mul`, `vHulten_fails_iff`, `vSales_lt_elasticity`: the
  upstream elasticity is `μ` times its sales share, so sales-based Hulten
  holds iff `μ = 1`, and with `μ > 1` sales shares understate the upstream
  sector's importance; the cost-based weight is exact. The wedge comes from
  profits inflating GDP, not from a distorted allocation.

**Scope.** Markups are exogenous wedges, fixed when productivity changes;
labour is the only factor and is inelastic; the Cobb–Douglas demand and
cost-share conditions are imposed as equilibrium conditions (the
optimization behind them is not re-derived). Productivity results are exact
log changes, not derivatives. Only these two small networks are treated here; the
general Cobb–Douglas network with markups (cost-based Leontief inverse) is
`Bridges/Networks/MarkupNetwork`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import EconLean.Macro.Hulten

@[expose] public section

noncomputable section

namespace Econ
namespace NetMarkups

open Real Finset

section Horizontal

variable {ι : Type*} [Fintype ι]

/-- Labour in sector `i`: `(a_i/μ_i) / Σ_j a_j/μ_j`. -/
def labor (a μ : ι → ℝ) (i : ι) : ℝ := (a i / μ i) / ∑ j, a j / μ j

/-- Log final output with productivities `A` and markups `μ`. -/
def logY (a A μ : ι → ℝ) : ℝ := ∑ i, a i * log (A i * labor a μ i)

/-- Efficient log output (equal markups): `Σ a_i log (A_i a_i)`. -/
def logYEff (a A : ι → ℝ) : ℝ := ∑ i, a i * log (A i * a i)

/-- Sector `i`'s sales `p_i x_i = (μ_i / A_i) (A_i l_i)` (wage `1`). -/
def sales (a A μ : ι → ℝ) (i : ι) : ℝ := μ i / A i * (A i * labor a μ i)

variable {a A μ : ι → ℝ}

theorem sum_a_div_mu_pos [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) :
    0 < ∑ j, a j / μ j :=
  sum_pos (fun j _ => div_pos (ha j) (hμ j)) univ_nonempty

theorem labor_pos [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) (i : ι) :
    0 < labor a μ i :=
  div_pos (div_pos (ha i) (hμ i)) (sum_a_div_mu_pos ha hμ)

/-- Labour market clears. -/
theorem sum_labor [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i) :
    ∑ i, labor a μ i = 1 := by
  unfold labor
  rw [← sum_div, div_self (sum_a_div_mu_pos ha hμ).ne']

/-- Horizontal equilibrium with markups: labour `l`, total spending `E`;
spending on good `i` (`p_i x_i = (μ_i/A_i)(A_i l_i)`) is the Cobb–Douglas
share `a_i E`, and labour clears. -/
def IsHEq (a A μ : ι → ℝ) (l : ι → ℝ) (E : ℝ) : Prop :=
  (∀ i, μ i / A i * (A i * l i) = a i * E) ∧ ∑ i, l i = 1

/-- **The equilibrium labour allocation is `labor a μ`.** -/
theorem isHEq_labor [Nonempty ι] (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i)
    {l : ι → ℝ} {E : ℝ} (h : IsHEq a A μ l E) : l = labor a μ := by
  have hl : ∀ i, l i = a i / μ i * E := by
    intro i
    have := h.1 i
    field_simp [(hA i).ne', (hμ i).ne'] at this ⊢
    linarith
  have hE : E = 1 / ∑ j, a j / μ j := by
    have h2 := h.2
    simp only [hl, ← sum_mul] at h2
    field_simp [(sum_a_div_mu_pos ha hμ).ne']
    linarith
  funext i
  rw [hl i, hE, labor]
  ring

/-- `labor a μ` is an equilibrium allocation. -/
theorem labor_isHEq [Nonempty ι] (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i) :
    IsHEq a A μ (labor a μ) (1 / ∑ j, a j / μ j) := by
  refine ⟨fun i => ?_, sum_labor ha hμ⟩
  unfold labor
  field_simp [(hA i).ne', (hμ i).ne', (sum_a_div_mu_pos ha hμ).ne']

/-- **Sales shares equal the Cobb–Douglas expenditure shares.** -/
theorem salesShare_eq [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hA : ∀ i, 0 < A i) (hμ : ∀ i, 0 < μ i) (i : ι) :
    sales a A μ i / ∑ j, sales a A μ j = a i := by
  have hs : ∀ j, sales a A μ j = a j / ∑ k, a k / μ k := by
    intro j
    unfold sales labor
    field_simp [(hA j).ne', (hμ j).ne']
  simp only [hs]
  rw [← sum_div, h1, div_div_div_cancel_right₀ (sum_a_div_mu_pos ha hμ).ne', div_one]

/-- **Hulten's theorem survives fixed markups in the horizontal economy**:
the exact log-output change for any productivity change is the
sales-weighted log-productivity change. -/
theorem hulten_markups [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i)
    {A' : ι → ℝ} (hA : ∀ i, 0 < A i) (hA' : ∀ i, 0 < A' i) :
    logY a A' μ - logY a A μ = ∑ i, a i * (log (A' i) - log (A i)) := by
  unfold logY
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hl := (labor_pos ha hμ i).ne'
  rw [log_mul (hA' i).ne' hl, log_mul (hA i).ne' hl]
  ring

/-- Output gap relative to the efficient allocation. -/
theorem logY_sub_efficient [Nonempty ι] (ha : ∀ i, 0 < a i) (hμ : ∀ i, 0 < μ i)
    (hA : ∀ i, 0 < A i) :
    logY a A μ - logYEff a A = ∑ i, a i * log (labor a μ i / a i) := by
  unfold logY logYEff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hl := (labor_pos ha hμ i).ne'
  rw [log_mul (hA i).ne' hl, log_mul (hA i).ne' (ha i).ne', log_div hl (ha i).ne']
  ring

/-- **Misallocation lowers output**: `log Y ≤ log Y_eff`. -/
theorem misallocation_le [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hμ : ∀ i, 0 < μ i) (hA : ∀ i, 0 < A i) : logY a A μ ≤ logYEff a A := by
  have key : ∑ i, a i * log (labor a μ i / a i) ≤ 0 := by
    calc ∑ i, a i * log (labor a μ i / a i) ≤ ∑ i, a i * (labor a μ i / a i - 1) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (log_le_sub_one_of_pos (div_pos (labor_pos ha hμ i) (ha i))) (ha i).le
      _ = ∑ i, labor a μ i - ∑ i, a i := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by field_simp [(ha i).ne']
      _ = 0 := by rw [sum_labor ha hμ, h1, sub_self]
  linarith [logY_sub_efficient ha hμ hA (A := A)]

/-- **No misallocation iff markups are uniform.** -/
theorem misallocation_eq_iff [Nonempty ι] (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (hμ : ∀ i, 0 < μ i) (hA : ∀ i, 0 < A i) :
    logY a A μ = logYEff a A ↔ ∀ i j, μ i = μ j := by
  have hsum := sum_a_div_mu_pos ha hμ
  constructor
  · intro h
    have heq : ∀ i, labor a μ i = a i := by
      by_contra hne
      simp only [not_forall] at hne
      obtain ⟨k, hk⟩ := hne
      have hlt : ∑ i, a i * log (labor a μ i / a i) < ∑ i, a i * (labor a μ i / a i - 1) := by
        refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
          (log_le_sub_one_of_pos (div_pos (labor_pos ha hμ i) (ha i))) (ha i).le)
          ⟨k, mem_univ _, mul_lt_mul_of_pos_left
            (log_lt_sub_one_of_pos (div_pos (labor_pos ha hμ k) (ha k))
              fun h' => hk ((div_eq_one_iff_eq (ha k).ne').1 h')) (ha k)⟩
      have h2 : ∑ i, a i * (labor a μ i / a i - 1) = 0 := by
        rw [show ∑ i, a i * (labor a μ i / a i - 1) = ∑ i, labor a μ i - ∑ i, a i by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by field_simp [(ha i).ne']]
        rw [sum_labor ha hμ, h1, sub_self]
      have := logY_sub_efficient ha hμ hA (A := A)
      linarith
    have hm : ∀ i, μ i = 1 / ∑ j, a j / μ j := by
      intro i
      have := heq i
      unfold labor at this
      field_simp [(hμ i).ne', hsum.ne', (ha i).ne'] at this
      field_simp [hsum.ne']
      linarith
    intro i j
    rw [hm i, hm j]
  · intro h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have heq : ∀ i, labor a μ i = a i := by
      intro i
      have hs : ∑ j, a j / μ j = 1 / μ i₀ := by
        rw [show ∑ j, a j / μ j = ∑ j, a j / μ i₀ from sum_congr rfl fun j _ => by rw [h j i₀],
          ← sum_div, h1]
      unfold labor
      rw [hs, h i i₀]
      field_simp [(hμ i₀).ne']
    rw [← sub_eq_zero, logY_sub_efficient ha hμ hA]
    exact sum_eq_zero fun i _ => by rw [heq i, div_self (ha i).ne', log_one, mul_zero]

/-- Link to `Macro/Hulten`: the efficient level is the planner's `log Y*`. -/
theorem logYEff_eq (H : Econ.Hulten.Horizontal ι) : logYEff H.a H.A = log H.maxOutput :=
  H.log_maxOutput.symm

/-- Link to `Macro/Hulten`: `logY` is the log of that module's output at the
markup allocation. -/
theorem logY_eq_log_output [Nonempty ι] (H : Econ.Hulten.Horizontal ι) (hμ : ∀ i, 0 < μ i) :
    logY H.a H.A μ = log (H.output (labor H.a μ)) := by
  unfold logY Econ.Hulten.Horizontal.output
  rw [log_prod]
  · exact sum_congr rfl fun i _ =>
      (log_rpow (mul_pos (H.hA i) (labor_pos H.ha hμ i)) _).symm
  · exact fun i _ => (rpow_pos_of_pos (mul_pos (H.hA i) (labor_pos H.ha hμ i)) _).ne'

end Horizontal

section Vertical

/-- Vertical equilibrium: upstream labour `l₁`, downstream labour `l₂`,
upstream price `p₁`, downstream cost `C`. Competitive upstream pricing
`p₁ = 1/A₁`, Cobb–Douglas cost shares `l₂ = (1 − ω) C`, `p₁ (A₁ l₁) = ω C`,
`C = l₂ + p₁ (A₁ l₁)` (an accounting identity, implied by the two share
conditions), and labour clearing. -/
def IsVEq (ω A₁ l₁ l₂ p₁ C : ℝ) : Prop :=
  p₁ = 1 / A₁ ∧ l₂ = (1 - ω) * C ∧ p₁ * (A₁ * l₁) = ω * C ∧ C = l₂ + p₁ * (A₁ * l₁) ∧
    l₁ + l₂ = 1

/-- **The vertical equilibrium allocation**: `l₁ = ω`, `l₂ = 1 − ω`, `C = 1`,
whatever the markup. -/
theorem isVEq_labor {ω A₁ l₁ l₂ p₁ C : ℝ} (hA₁ : 0 < A₁) (h : IsVEq ω A₁ l₁ l₂ p₁ C) :
    l₁ = ω ∧ l₂ = 1 - ω ∧ C = 1 := by
  obtain ⟨hp, h2, h1, hC, hl⟩ := h
  have hx : p₁ * (A₁ * l₁) = l₁ := by rw [hp]; field_simp [hA₁.ne']
  rw [hx] at h1 hC
  have : C = 1 := by linarith
  subst this
  refine ⟨by linarith, by linarith, rfl⟩

/-- Vertical equilibrium with markup pricing: in addition, downstream revenue
(nominal GDP, all final spending) is `μ` times its cost (the reduced form of
pricing at `μ` times unit cost under constant returns; the technology
`Y = A₂ l₂^{1−ω} x₁^ω` enters through `vLogY`). -/
def IsVEqGDP (ω A₁ μ l₁ l₂ p₁ C PY : ℝ) : Prop := IsVEq ω A₁ l₁ l₂ p₁ C ∧ PY = μ * C

/-- **Equilibrium shares, derived.** GDP is `μ`, the upstream sales share is
`ω / μ`, and the downstream cost share of the upstream input is `ω`. -/
theorem vEq_shares {ω A₁ μ l₁ l₂ p₁ C PY : ℝ} (hA₁ : 0 < A₁)
    (h : IsVEqGDP ω A₁ μ l₁ l₂ p₁ C PY) :
    PY = μ ∧ p₁ * (A₁ * l₁) / PY = ω / μ ∧ p₁ * (A₁ * l₁) / C = ω := by
  obtain ⟨hv, hPY⟩ := h
  obtain ⟨hl₁, -, hC⟩ := isVEq_labor hA₁ hv
  have hx : p₁ * (A₁ * l₁) = ω := by rw [hv.1, hl₁]; field_simp [hA₁.ne']
  rw [hC, mul_one] at hPY
  refine ⟨hPY, ?_, ?_⟩
  · rw [hx, hPY]
  · rw [hx, hC, div_one]

/-- An equilibrium exists, with positive labour in both sectors and positive
GDP when `0 < ω < 1` and `μ > 0`. -/
theorem vEq_exists {ω A₁ μ : ℝ} (hA₁ : 0 < A₁) (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) :
    IsVEqGDP ω A₁ μ ω (1 - ω) (1 / A₁) 1 μ ∧ 0 < ω ∧ 0 < 1 - ω ∧ 0 < μ := by
  refine ⟨⟨⟨rfl, by ring, ?_, ?_, by ring⟩, by ring⟩, hω0, by linarith, hμ⟩
  · field_simp [hA₁.ne']
  · field_simp [hA₁.ne']; ring

/-- Upstream labour (Cobb–Douglas cost share `ω` of the downstream producer). -/
def vLabor1 (ω : ℝ) : ℝ := ω

/-- Downstream labour. -/
def vLabor2 (ω : ℝ) : ℝ := 1 - ω

/-- Log final output `log (A₂ l₂^{1−ω} (A₁ l₁)^ω)`. -/
def vLogY (ω A₁ A₂ : ℝ) : ℝ :=
  log A₂ + (1 - ω) * log (vLabor2 ω) + ω * log (A₁ * vLabor1 ω)

/-- Upstream sales `p₁ x₁ = (1/A₁)(A₁ l₁)` (competitive, wage `1`). -/
def vSales1 (ω A₁ : ℝ) : ℝ := 1 / A₁ * (A₁ * vLabor1 ω)

/-- Nominal GDP: the downstream price `μ ×` unit cost times output, i.e.
`μ` times total cost `l₂ + p₁ x₁`. -/
def vGDP (ω A₁ μ : ℝ) : ℝ := μ * (vLabor2 ω + vSales1 ω A₁)

variable {ω A₁ A₂ μ : ℝ}

/-- The closed forms below are the equilibrium values: upstream sales
`p₁ x₁` and GDP `P Y`. -/
theorem vEq_closed_forms {ω A₁ μ l₁ l₂ p₁ C PY : ℝ} (hA₁ : 0 < A₁)
    (h : IsVEqGDP ω A₁ μ l₁ l₂ p₁ C PY) :
    vSales1 ω A₁ = p₁ * (A₁ * l₁) ∧ vGDP ω A₁ μ = PY := by
  obtain ⟨hv, hPY⟩ := h
  obtain ⟨hl₁, -, hC⟩ := isVEq_labor hA₁ hv
  have hx : p₁ * (A₁ * l₁) = ω := by rw [hv.1, hl₁]; field_simp [hA₁.ne']
  have hs : vSales1 ω A₁ = ω := by simp only [vSales1, vLabor1]; field_simp [hA₁.ne']
  refine ⟨by rw [hs, hx], ?_⟩
  rw [hPY, hC, vGDP, hs, vLabor2]
  ring

/-- **Upstream sales share is `ω / μ`.** -/
theorem vSalesShare1 (hA₁ : 0 < A₁) (hμ : 0 < μ) : vSales1 ω A₁ / vGDP ω A₁ μ = ω / μ := by
  simp only [vGDP, vSales1, vLabor1, vLabor2]
  field_simp [hA₁.ne', hμ.ne']
  ring

/-- **The cost-based weight**: the downstream cost share of the upstream
input, `p₁ x₁ / (l₂ + p₁ x₁)`, is `ω`. In this one-path network, where all
final demand is downstream, it equals Baqaee–Farhi's cost-based Domar weight
of the upstream sector. -/
theorem vCostShare1 (hA₁ : 0 < A₁) : vSales1 ω A₁ / (vLabor2 ω + vSales1 ω A₁) = ω := by
  simp only [vSales1, vLabor1, vLabor2]
  field_simp [hA₁.ne']
  ring

/-- **The output elasticity to upstream productivity is `ω`** (meaningful for
`ω < 1`, where `log (1 − ω)` is not a junk value), exactly: scaling
`A₁` by `eᵗ` raises `log Y` by `ω t`. -/
theorem vHulten (hω : 0 < ω) (hA₁ : 0 < A₁) (t : ℝ) :
    vLogY ω (A₁ * exp t) A₂ - vLogY ω A₁ A₂ = ω * t := by
  unfold vLogY vLabor1
  rw [mul_comm A₁ (exp t), mul_assoc, log_mul (exp_pos t).ne' (mul_pos hA₁ hω).ne', log_exp]
  ring

/-- Downstream productivity: scaling `A₂` by `eᵗ` raises `log Y` by `t`
(the downstream sector's sales `P Y` are all of GDP, so its sales share is
`1`). -/
theorem vHulten2 (hA₂ : 0 < A₂) (t : ℝ) :
    vLogY ω A₁ (A₂ * exp t) - vLogY ω A₁ A₂ = t := by
  unfold vLogY
  rw [log_mul hA₂.ne' (exp_pos t).ne', log_exp]
  ring

/-- Link to `Macro/Hulten`: the vertical economy's log output at the markup
equilibrium is the planner's `log Y*` (no misallocation). -/
theorem vLogY_eq (V : Econ.Hulten.Vertical) : vLogY V.ω V.A₁ V.A₂ = log V.maxOutput := by
  rw [V.log_maxOutput]
  rfl

/-- The elasticity is `μ` times the sales share. -/
theorem vElasticity_eq_mul (hA₁ : 0 < A₁) (hμ : 0 < μ) :
    ω = μ * (vSales1 ω A₁ / vGDP ω A₁ μ) := by
  rw [vSalesShare1 hA₁ hμ]
  field_simp

/-- **Sales-based Hulten holds iff there is no markup.** -/
theorem vHulten_fails_iff (hω : 0 < ω) (hA₁ : 0 < A₁) (hμ : 0 < μ) :
    vSales1 ω A₁ / vGDP ω A₁ μ = ω ↔ μ = 1 := by
  rw [vSalesShare1 hA₁ hμ, div_eq_iff hμ.ne']
  constructor
  · intro h
    have : ω * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hω.ne'
    · linarith
  · rintro rfl; ring

/-- **With a markup above one, sales shares understate the upstream sector's
importance.** -/
theorem vSales_lt_elasticity (hω : 0 < ω) (hA₁ : 0 < A₁) (hμ : 1 < μ) :
    vSales1 ω A₁ / vGDP ω A₁ μ < ω := by
  rw [vSalesShare1 hA₁ (by linarith), div_lt_iff₀ (by linarith)]
  nlinarith

end Vertical

end NetMarkups
end Econ
