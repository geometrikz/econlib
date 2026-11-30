/-
# Some unpleasant monetarist arithmetic (Sargent–Wallace)

Sargent and Wallace (1981), "Some Unpleasant Monetarist Arithmetic",
FRB Minneapolis Quarterly Review; Ljungqvist and Sargent, *Recursive
Macroeconomic Theory*, ch. 26 (the simple version with constant real
money demand).

**Setting.** Population grows by the gross factor `G > 0`. Real government
debt per capita evolves as `b_{t+1} = R b_t + d − s_t` (`debtPath`), where
`R = (1 + r)/G > 0` is the gross real interest rate net of growth, `d` the
per-capita primary deficit and `s_t` per-capita seigniorage. Fiscal policy
is dominant: `d` is fixed. Monetary policy chooses seigniorage `s_t` for
`t < T`; from `T` on, debt is held constant (`steady_iff`). With constant
per-capita real money demand `h > 0`, steady inflation `π > −1` yields
per-capita seigniorage `σ(π) = h(1 − 1/(G(1 + π)))` (`seign`), strictly
increasing and bounded by `h`. Seigniorage before `T` should itself be
implementable (`s_t < h`); this is not needed for the results.

**Results.**
* `debtPath_eq`: `b_T = R^T b_0 + Σ_{t<T} R^{T−1−t} (d − s_t)`.
* `steady_iff`: debt is constant from `T` on iff `s_t = d + (R − 1) b_T`
  for all `t ≥ T`, so higher inflation starts at `T` itself.
* `inflation_iff`: for `s < h`, the unique steady inflation with
  `σ(π) = s` is `π = h/(G(h − s)) − 1`; `infeasible`, `tight_infeasible`:
  if the required seigniorage is at least `h`, no steady inflation
  finances it.
* `debt_strictAnti`: lower seigniorage before `T` (pointwise, strictly at
  some date) means strictly more debt at `T`.
* `pleasant_now`: tighter money lowers inflation at the dates where
  seigniorage is cut, but `unpleasant`: **if `r > n` (`R > 1`), steady
  inflation after `T` is strictly higher**; `pleasant_if_R_lt_one`: with
  `R < 1` the conclusion reverses, so `r > n` is essential.

**Deviations.** Constant real money demand (Sargent–Wallace's Cagan-demand
case, where even current inflation can rise, is not formalized);
deterministic.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace UnpleasantArithmetic

open Finset

/-- Primitives. -/
structure Params where
  R : ℝ
  d : ℝ
  h : ℝ
  b0 : ℝ
  G : ℝ
  hR : 0 < R
  hh : 0 < h
  hG : 0 < G

namespace Params

variable (P : Params)

/-- The debt path given a seigniorage path. -/
def debtPath (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => P.b0
  | t + 1 => P.R * debtPath s t + P.d - s t

theorem debtPath_eq (s : ℕ → ℝ) (T : ℕ) :
    P.debtPath s T = P.R ^ T * P.b0 + ∑ t ∈ range T, P.R ^ (T - 1 - t) * (P.d - s t) := by
  induction T with
  | zero => simp [debtPath]
  | succ T ih =>
    rw [debtPath, ih, sum_range_succ, mul_add, mul_sum, pow_succ]
    have : ∀ t ∈ range T, P.R * (P.R ^ (T - 1 - t) * (P.d - s t)) =
        P.R ^ (T + 1 - 1 - t) * (P.d - s t) := by
      intro t ht
      have ht' : t < T := mem_range.1 ht
      rw [show T + 1 - 1 - t = (T - 1 - t) + 1 by omega, pow_succ]; ring
    rw [sum_congr rfl this]
    simp
    ring

/-- **Constant debt from `T` on** iff seigniorage covers the deficit
plus interest net of growth. -/
theorem steady_iff (s : ℕ → ℝ) (T : ℕ) :
    (∀ t, T ≤ t → P.debtPath s t = P.debtPath s T) ↔
      ∀ t, T ≤ t → s t = P.d + (P.R - 1) * P.debtPath s T := by
  constructor
  · intro h t ht
    have e1 := h t ht
    have e2 := h (t + 1) (by omega)
    rw [debtPath, e1] at e2
    linarith
  · intro h t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [debtPath, ih, h t ht]; ring

/-- Steady-state per-capita seigniorage at inflation `π`. -/
def seign (π : ℝ) : ℝ := P.h * (1 - 1 / (P.G * (1 + π)))

theorem seign_lt (π : ℝ) (hπ : -1 < π) : P.seign π < P.h := by
  have : 0 < 1 / (P.G * (1 + π)) := div_pos one_pos (mul_pos P.hG (by linarith))
  rw [seign]; nlinarith [P.hh]

theorem seign_strictMonoOn : StrictMonoOn P.seign (Set.Ioi (-1)) := by
  intro a ha b hb hab
  have ha' : 0 < P.G * (1 + a) := mul_pos P.hG (by simp at ha; linarith)
  have hb' : 0 < P.G * (1 + b) := mul_pos P.hG (by simp at hb; linarith)
  have : 1 / (P.G * (1 + b)) < 1 / (P.G * (1 + a)) :=
    one_div_lt_one_div_of_lt ha' (by nlinarith [P.hG])
  rw [seign, seign]; nlinarith [P.hh]

/-- **Steady inflation.** -/
theorem inflation_iff {s π : ℝ} (hs : s < P.h) (hπ : -1 < π) :
    P.seign π = s ↔ π = P.h / (P.G * (P.h - s)) - 1 := by
  have h1 : 0 < P.G * (1 + π) := mul_pos P.hG (by linarith)
  have h2 : 0 < P.G * (P.h - s) := mul_pos P.hG (by linarith)
  have hG := P.hG.ne'
  have hh := P.hh.ne'
  have h1' : 1 + π ≠ 0 := by linarith
  rw [seign]
  constructor
  · intro e
    rw [eq_sub_iff_add_eq, eq_div_iff h2.ne']
    field_simp at e
    field_simp
    linear_combination e
  · intro e
    rw [e]
    have : 1 + (P.h / (P.G * (P.h - s)) - 1) = P.h / (P.G * (P.h - s)) := by ring
    rw [this]
    field_simp
    ring

/-- **Infeasibility** beyond the seigniorage maximum. -/
theorem infeasible {s : ℝ} (hs : P.h ≤ s) (π : ℝ) (hπ : -1 < π) : P.seign π ≠ s :=
  fun e => absurd (P.seign_lt π hπ) (by rw [e]; linarith)

/-- **Too tight**: if the required steady seigniorage reaches `h`, no steady
inflation finances the debt. -/
theorem tight_infeasible {s : ℕ → ℝ} {T : ℕ}
    (hs : P.h ≤ P.d + (P.R - 1) * P.debtPath s T) (π : ℝ) (hπ : -1 < π) :
    P.seign π ≠ P.d + (P.R - 1) * P.debtPath s T :=
  P.infeasible hs π hπ

/-- **Tighter money raises future debt.** -/
theorem debt_strictAnti {s s' : ℕ → ℝ} {T : ℕ} (hle : ∀ t < T, s' t ≤ s t)
    (hlt : ∃ t < T, s' t < s t) : P.debtPath s T < P.debtPath s' T := by
  rw [P.debtPath_eq, P.debtPath_eq]
  have hpos : ∀ k : ℕ, 0 < P.R ^ k := fun k => pow_pos P.hR k
  have := sum_lt_sum (s := range T)
    (f := fun t => P.R ^ (T - 1 - t) * (P.d - s t)) (g := fun t => P.R ^ (T - 1 - t) * (P.d - s' t))
    (fun t ht => mul_le_mul_of_nonneg_left (by linarith [hle t (mem_range.1 ht)]) (hpos _).le)
    (by obtain ⟨t, ht, hlt⟩ := hlt
        exact ⟨t, mem_range.2 ht, mul_lt_mul_of_pos_left (by linarith) (hpos _)⟩)
  linarith

/-- **Pleasant now**: where seigniorage is cut, inflation is lower. -/
theorem pleasant_now {π π' σ σ' : ℝ} (hπ : -1 < π) (hπ' : -1 < π') (hlt : σ' < σ)
    (h : P.seign π = σ) (h' : P.seign π' = σ') : π' < π := by
  by_contra hc
  push Not at hc
  have := P.seign_strictMonoOn.monotoneOn hπ hπ' hc
  linarith

theorem inflation_lt_of_seign_lt {π π' : ℝ} (hπ : -1 < π) (hπ' : -1 < π')
    (h : P.seign π < P.seign π') : π < π' := by
  by_contra hc
  push Not at hc
  have := P.seign_strictMonoOn.monotoneOn hπ' hπ hc
  linarith

/-- **Unpleasant monetarist arithmetic**: with `R > 1`, tighter money before
`T` means strictly higher steady inflation after `T`. -/
theorem unpleasant (hR1 : 1 < P.R) {s s' : ℕ → ℝ} {T : ℕ} (hle : ∀ t < T, s' t ≤ s t)
    (hlt : ∃ t < T, s' t < s t) {π π' : ℝ} (hπ : -1 < π) (hπ' : -1 < π')
    (h : P.seign π = P.d + (P.R - 1) * P.debtPath s T)
    (h' : P.seign π' = P.d + (P.R - 1) * P.debtPath s' T) : π < π' := by
  have hb := P.debt_strictAnti hle hlt
  refine P.inflation_lt_of_seign_lt hπ hπ' ?_
  rw [h, h']; nlinarith

/-- **`r > n` is essential**: with `R < 1` tighter money now lowers steady
inflation later. -/
theorem pleasant_if_R_lt_one (hR1 : P.R < 1) {s s' : ℕ → ℝ} {T : ℕ} (hle : ∀ t < T, s' t ≤ s t)
    (hlt : ∃ t < T, s' t < s t) {π π' : ℝ} (hπ : -1 < π) (hπ' : -1 < π')
    (h : P.seign π = P.d + (P.R - 1) * P.debtPath s T)
    (h' : P.seign π' = P.d + (P.R - 1) * P.debtPath s' T) : π' < π := by
  have hb := P.debt_strictAnti hle hlt
  refine P.inflation_lt_of_seign_lt hπ' hπ ?_
  rw [h, h']; nlinarith

end Params
end UnpleasantArithmetic
end Econ

end
