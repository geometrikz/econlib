/-
# The Balassa–Samuelson effect

Balassa (1964); Samuelson (1964); Obstfeld and Rogoff, *Foundations of
International Macroeconomics*, §4.2.

**Setting.** A small open economy produces a tradable good (price `1`,
fixed by world markets) and a nontradable good (price `p_N`) with
Cobb–Douglas technologies `Y_T = A_T K^α L^{1−α}` and
`Y_N = A_N K^β L^{1−β}`, `α, β ∈ (0, 1)`. Capital is internationally mobile
at the world rental rate `r > 0`; labor is mobile across sectors at wage
`w > 0`. Competitive firms in both sectors make zero profit, i.e. price
equals unit cost: `1 = c_α(r, w)/A_T` and `p_N = c_β(r, w)/A_N`, where
`c_a(r, w) = r^a w^{1−a}/(a^a (1−a)^{1−a})` is the Cobb–Douglas unit cost
(`unitCost`, `IsEq`, which also requires `r, w > 0`). The consumer price index is `P = p_N^γ` with
nontradable share `γ ∈ (0, 1]`.

**Results.**
* `log_wage`: `log w = (log A_T + log(α^α(1−α)^{1−α}) − α log r)/(1 − α)`:
  the wage is pinned down by tradable productivity alone.
* `log_pN`: `log p_N = ((1−β)/(1−α)) log A_T − log A_N + const(r)`.
* `balassa_samuelson`: for two countries facing the same `r`,
  `log(p_N/p_N*) = ((1−β)/(1−α)) log(A_T/A_T*) − log(A_N/A_N*)`, and
  `log(P/P*) = γ ·` that (`balassa_samuelson_cpi`).
* `richer_dearer`: with equal nontradable productivity, higher tradable
  productivity means a higher relative price of nontradables and a higher
  price level (real appreciation).

**Deviations.** Small open economy with a fixed world interest rate;
Cobb–Douglas technologies; incomplete specialization (both zero-profit
conditions bind); law of one price for tradables (`p_T = 1` in a common
currency in both countries), so a higher `P/P*` is a real appreciation;
CPI `P = p_N^γ` drops the Cobb–Douglas normalizing constant, which cancels
in cross-country ratios.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace BalassaSamuelson

open Real

/-- Cobb–Douglas unit cost. -/
def unitCost (a r w : ℝ) : ℝ := r ^ a * w ^ (1 - a) / (a ^ a * (1 - a) ^ (1 - a))

/-- Zero profit in both sectors. -/
def IsEq (α β AT AN r w pN : ℝ) : Prop :=
  0 < r ∧ 0 < w ∧ 1 = unitCost α r w / AT ∧ pN = unitCost β r w / AN

/-- The normalizing constant `a^a (1−a)^{1−a}`. -/
def kappa (a : ℝ) : ℝ := a ^ a * (1 - a) ^ (1 - a)

theorem kappa_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < kappa a := by
  unfold kappa; have : 0 < 1 - a := by linarith
  positivity

theorem log_unitCost {a r w : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hw : 0 < w) :
    log (unitCost a r w) = a * log r + (1 - a) * log w - log (kappa a) := by
  unfold unitCost
  rw [show a ^ a * (1 - a) ^ (1 - a) = kappa a from rfl,
    log_div (by positivity) (kappa_pos ha0 ha1).ne', log_mul (by positivity) (by positivity),
    log_rpow hr, log_rpow hw]

/-- **The wage depends only on tradable productivity** (given `r`). -/
theorem log_wage {α β AT AN r w pN : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hAT : 0 < AT)
    (h : IsEq α β AT AN r w pN) :
    log w = (log AT + log (kappa α) - α * log r) / (1 - α) := by
  obtain ⟨hr, hw, h1, -⟩ := h
  rw [eq_div_iff hAT.ne', one_mul] at h1
  have := congrArg log h1
  rw [log_unitCost hα0 hα1 hr hw] at this
  have : 1 - α ≠ 0 := by linarith
  rw [eq_div_iff this]; linarith

/-- **The relative price of nontradables.** -/
theorem log_pN {α β AT AN r w pN : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hAT : 0 < AT) (hAN : 0 < AN) (h : IsEq α β AT AN r w pN) :
    log pN = (1 - β) / (1 - α) * log AT - log AN +
      (β * log r + (1 - β) * (log (kappa α) - α * log r) / (1 - α) - log (kappa β)) := by
  have hwlog := log_wage hα0 hα1 hAT h
  obtain ⟨hr, hw, -, h2⟩ := h
  have hc : unitCost β r w ≠ 0 := by
    unfold unitCost; have := kappa_pos hβ0 hβ1; unfold kappa at this; positivity
  rw [h2, log_div hc hAN.ne', log_unitCost hβ0 hβ1 hr hw, hwlog]
  have : 1 - α ≠ 0 := by linarith
  field_simp; ring

theorem pN_pos {α β AT AN r w pN : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hAN : 0 < AN)
    (h : IsEq α β AT AN r w pN) : 0 < pN := by
  obtain ⟨hr, hw, -, h2⟩ := h
  rw [h2]; unfold unitCost
  have := kappa_pos hβ0 hβ1; unfold kappa at this
  positivity

/-- **The Balassa–Samuelson effect.** -/
theorem balassa_samuelson {α β AT AN AT' AN' r w w' pN pN' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hAT : 0 < AT) (hAN : 0 < AN) (hAT' : 0 < AT') (hAN' : 0 < AN')
    (h : IsEq α β AT AN r w pN) (h' : IsEq α β AT' AN' r w' pN') :
    log (pN / pN') = (1 - β) / (1 - α) * log (AT / AT') - log (AN / AN') := by
  rw [log_div (pN_pos hβ0 hβ1 hAN h).ne' (pN_pos hβ0 hβ1 hAN' h').ne', log_div hAT.ne' hAT'.ne',
    log_div hAN.ne' hAN'.ne', log_pN hα0 hα1 hβ0 hβ1 hAT hAN h, log_pN hα0 hα1 hβ0 hβ1 hAT' hAN' h']
  ring

/-- **CPI ratio** with `P = p_N^γ`. -/
theorem cpi_ratio {γ pN pN' : ℝ} (hpN : 0 < pN) (hpN' : 0 < pN') :
    log (pN ^ γ / pN' ^ γ) = γ * log (pN / pN') := by
  rw [← div_rpow hpN.le hpN'.le, log_rpow (div_pos hpN hpN')]

/-- **Balassa–Samuelson for the CPI.** -/
theorem balassa_samuelson_cpi {α β γ AT AN AT' AN' r w w' pN pN' : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hAT : 0 < AT) (hAN : 0 < AN) (hAT' : 0 < AT')
    (hAN' : 0 < AN') (h : IsEq α β AT AN r w pN) (h' : IsEq α β AT' AN' r w' pN') :
    log (pN ^ γ / pN' ^ γ) = γ * ((1 - β) / (1 - α) * log (AT / AT') - log (AN / AN')) := by
  rw [cpi_ratio (pN_pos hβ0 hβ1 hAN h) (pN_pos hβ0 hβ1 hAN' h'),
    balassa_samuelson hα0 hα1 hβ0 hβ1 hAT hAN hAT' hAN' h h']

/-- **Richer countries are dearer**: with equal nontradable productivity,
higher tradable productivity raises the relative price of nontradables and
the CPI. -/
theorem richer_dearer {α β γ AT AN AT' r w w' pN pN' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hAT' : 0 < AT') (hAN : 0 < AN)
    (h : IsEq α β AT AN r w pN) (h' : IsEq α β AT' AN r w' pN') (hlt : AT' < AT) :
    pN' < pN ∧ pN' ^ γ < pN ^ γ := by
  have hAT : 0 < AT := hAT'.trans hlt
  have hpN := pN_pos hβ0 hβ1 hAN h
  have hpN' := pN_pos hβ0 hβ1 hAN h'
  have key := balassa_samuelson hα0 hα1 hβ0 hβ1 hAT hAN hAT' hAN h h'
  rw [div_self hAN.ne', log_one, sub_zero] at key
  have hpos : 0 < log (AT / AT') := log_pos ((one_lt_div hAT').2 hlt)
  have hc : 0 < (1 - β) / (1 - α) := div_pos (by linarith) (by linarith)
  have : 0 < log (pN / pN') := by rw [key]; positivity
  have hgt : pN' < pN := by
    have := (log_pos_iff (div_pos hpN hpN').le).1 this
    rwa [one_lt_div hpN'] at this
  exact ⟨hgt, rpow_lt_rpow hpN'.le hgt hγ⟩

end BalassaSamuelson
end Econ

end
