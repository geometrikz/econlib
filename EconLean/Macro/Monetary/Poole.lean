/-
# Instrument choice under uncertainty (Poole)

Poole (1970), "Optimal Choice of Monetary Policy Instruments in a Simple
Stochastic Macro Model", QJE; Walsh, *Monetary Theory and Policy*, 3rd ed.,
§11.2 (instrument choice); Romer, *Advanced Macroeconomics*, ch. 12
(discussion of the Poole analysis).

**Setting.** A static IS–LM model with output `y` and interest rate `i`
(deviations from target): the IS curve `y = −a i + u` and money-market
equilibrium `m = y − c i + v`, with `a, c > 0`. Demand shocks `u` and
money-demand shocks `v` are drawn from a finite joint distribution with
mean zero, zero covariance and variances `σ_u², σ_v²` (`ShockDist`). The
central bank sets either the interest rate (`i = 0`) or the money supply
(`m = 0`) before shocks are realized and wants to minimize `E y²`.

**Results.**
* `interest_target`: with `i = 0`, `y = u` (the money stock adjusts
  endogenously through the LM curve), so `E y² = σ_u²`
  (`loss_interest`).
* `money_target`: with `m = 0`, the unique outcome is
  `y = (c u − a v)/(a + c)`, so `E y² = (c²σ_u² + a²σ_v²)/(a + c)²`
  (`loss_money`).
* `money_better_iff`: money targeting gives lower output variance **iff**
  `a σ_v² < (a + 2c) σ_u²`: it is better when demand (IS) shocks dominate,
  worse when money-demand (LM) shocks dominate.
* `interest_better_iff`: interest-rate targeting is strictly better iff
  `(a + 2c) σ_u² < a σ_v²`.
* `interest_better_of_lm`, `money_better_of_is`: the polar cases.

**Deviations.** Static model; a combination policy (Poole's optimal
interest-rate response to money) is not formalized; finite distributions.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace Poole

open Finset

/-- A finite joint distribution of uncorrelated mean-zero shocks. -/
structure ShockDist (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  su : ℝ
  sv : ℝ
  hw : ∀ s, 0 ≤ w s
  hsum : ∑ s, w s = 1
  hu : ∑ s, w s * u s = 0
  hv : ∑ s, w s * v s = 0
  huv : ∑ s, w s * (u s * v s) = 0
  hsu : ∑ s, w s * u s ^ 2 = su
  hsv : ∑ s, w s * v s ^ 2 = sv

variable {ι : Type*} [Fintype ι]

/-- The IS–LM system given the instruments. -/
def IS (a y i u : ℝ) : Prop := y = -a * i + u
def LM (c m y i v : ℝ) : Prop := m = y - c * i + v

/-- **Interest-rate targeting**: `y = u`. -/
theorem interest_target {a y u : ℝ} (h : IS a y 0 u) : y = u := by
  simp [IS] at h; exact h

/-- **Money targeting**: the unique outcome. -/
theorem money_target {a c y i u v : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IS a y i u ∧ LM c 0 y i v ↔ y = (c * u - a * v) / (a + c) ∧ i = (u - y) / a := by
  have hac : a + c ≠ 0 := by linarith
  have ha' := ha.ne'
  unfold IS LM
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i = (u - y) / a := by field_simp; linarith
    refine ⟨?_, hi⟩
    rw [hi] at h2
    field_simp at h2 ⊢
    linear_combination -h2
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h2]; field_simp; ring, ?_⟩
    rw [h2, h1]; field_simp; ring

/-- Expected squared output under interest-rate targeting. -/
theorem loss_interest (D : ShockDist ι) : ∑ s, D.w s * D.u s ^ 2 = D.su := D.hsu

/-- Expected squared output under money targeting. -/
theorem loss_money (D : ShockDist ι) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∑ s, D.w s * ((c * D.u s - a * D.v s) / (a + c)) ^ 2 =
      (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 := by
  have hac : a + c ≠ 0 := by linarith
  have : ∀ s, D.w s * ((c * D.u s - a * D.v s) / (a + c)) ^ 2 =
      c ^ 2 / (a + c) ^ 2 * (D.w s * D.u s ^ 2) - 2 * a * c / (a + c) ^ 2 * (D.w s * (D.u s * D.v s))
        + a ^ 2 / (a + c) ^ 2 * (D.w s * D.v s ^ 2) := by
    intro s; field_simp; ring
  simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, D.hsu, D.huv, D.hsv]
  field_simp; ring

/-- **Poole's criterion.** -/
theorem money_better_iff (D : ShockDist ι) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 < D.su ↔ a * D.sv < (a + 2 * c) * D.su := by
  have hac : 0 < (a + c) ^ 2 := by positivity
  rw [div_lt_iff₀ hac]
  constructor <;> intro h <;> nlinarith

/-- **Poole's criterion, reverse direction.** -/
theorem interest_better_iff (D : ShockDist ι) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    D.su < (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 ↔ (a + 2 * c) * D.su < a * D.sv := by
  have hac : 0 < (a + c) ^ 2 := by positivity
  rw [lt_div_iff₀ hac]
  constructor <;> intro h <;> nlinarith

theorem su_nonneg (D : ShockDist ι) : 0 ≤ D.su := by
  rw [← D.hsu]; exact sum_nonneg fun s _ => mul_nonneg (D.hw s) (sq_nonneg _)

theorem sv_nonneg (D : ShockDist ι) : 0 ≤ D.sv := by
  rw [← D.hsv]; exact sum_nonneg fun s _ => mul_nonneg (D.hw s) (sq_nonneg _)

/-- **Only money-demand shocks**: interest-rate targeting is strictly better. -/
theorem interest_better_of_lm (D : ShockDist ι) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hsu0 : D.su = 0) (hsv_pos : 0 < D.sv) : D.su < (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 := by
  rw [hsu0]; positivity

/-- **Only demand shocks**: money targeting is strictly better. -/
theorem money_better_of_is (D : ShockDist ι) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hsu_pos : 0 < D.su) (hsv0 : D.sv = 0) : (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 < D.su := by
  rw [money_better_iff D ha hc, hsv0]; nlinarith

end Poole
end Econ

end
