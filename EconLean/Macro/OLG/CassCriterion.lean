/-
# The Cass–Balasko–Shell criterion: when is an OLG allocation efficient?

The pure-exchange analogue of Cass (1972), "On capital overaccumulation in the
aggregative, neoclassical model of economic growth: a complete
characterization", JET. Balasko and Shell (1980), "The overlapping-generations
model, I: the case of pure exchange without money", JET (the criterion
`∑ 1/‖p_t‖ = ∞` under uniform bounds); Okuno and Zilcha (1980), "On the
efficiency of a competitive equilibrium in infinite horizon monetary
economies", Review of Economic Studies.

**Setting.** The Samuelson exchange economy of `Macro/OLG/Samuelson.lean`:
one agent per generation, endowments `ω₁` young and `ω₂` old, utility
`log c₁ + β log c₂`, and an initial old who eat only at date 0. An allocation
`x` gives generation `t` the bundle `(x.young t, x.old (t + 1))`.

**Supporting prices.** For an interior allocation the date-`t` Arrow–Debreu
prices that support it (each generation's marginal rate of substitution
equals the relative price) are pinned down up to scale:
`p₀ = 1`, `p_{t+1} = p_t · β x.young t / x.old (t + 1)` (`mrsPrice`).

**The criterion.** For an interior allocation that clears every market with
equality and gives the young at least some `m > 0`:
* `isParetoOptimal_of_not_summable`: if `∑ 1/p_t = ∞` the allocation is
  Pareto optimal (no bound on `x.young` from below is needed here).
* `not_isParetoOptimal_of_summable`: if `∑ 1/p_t < ∞` it is not: shifting
  `δ_t = 1/(u_t p_t)` from each young to each old, with `u_t` falling by
  exactly `(1 + β)/(β x.young t · p_t)` each date, leaves every generation at
  least as well off and the initial old strictly better off.
* `isParetoOptimal_iff_not_summable`: both together.

**Competitive equilibria.** `IsWalrasEquilibrium q M x`: positive date prices
`q`, nonnegative outside money (nominal claims, in units of the `q`
numéraire) `M ≥ 0` held by the initial old, market
clearing, and each generation maximizing utility on its lifetime budget at
`q`. Then `q_t = q_0 p_t` (`price_eq_of_isWalrasEquilibrium`), and
`cass_criterion`: **a competitive equilibrium is Pareto optimal iff
`∑ 1/q_t = ∞`.**

**Corollaries** (the open item of `OLG/Samuelson.lean`):
* `autarky_isWalrasEquilibrium` and `autarky_isParetoOptimal_iff`: autarky is an
  equilibrium, and it is Pareto optimal iff `β ω₁ ≤ ω₂` (the classical case);
  in Samuelson's case `ω₂ < β ω₁` it is not.
* `golden_isParetoOptimal`: the golden-rule allocation is always Pareto
  optimal; `golden_isWalrasEquilibrium`: it is a competitive equilibrium at
  constant prices with outside money `M = β (ω₁ + ω₂)/(1 + β) − ω₂` when
  `ω₂ ≤ β ω₁`, and `golden_isWalrasEquilibrium_iff`: it is a competitive
  equilibrium at some prices iff `ω₂ ≤ β ω₁`.
* `samuelson_case`: if `ω₂ < β ω₁`, autarky is an inefficient equilibrium and
  the golden rule is an efficient equilibrium with strictly positive money.

**Deviations.** Log utility and stationary endowments (Balasko–Shell allow
general utilities with bounded curvature and general endowment streams). The
criterion is stated for allocations that exhaust endowments at every date
(otherwise they are trivially dominated) and, for the inefficiency direction,
whose young consumption is bounded away from zero (Balasko–Shell's
uniform interiority). Competitive equilibrium uses lifetime (Arrow–Debreu)
budgets for each generation; the initial old's claim `M` is the only outside
asset, and it is required to be nonnegative (fiat money, not debt of the
initial old); with `M < 0` allowed the golden rule would be an equilibrium for
all parameters. `IsWalrasEquilibrium` uses date prices and lifetime budgets;
by Walras' law the claim `M` rolls over at constant nominal value, so it
corresponds to the sequential-markets equilibrium with fiat money;
`isWalrasEquilibrium_of_isMonetaryEquilibrium` proves this for the stationary
monetary equilibrium of `Samuelson.lean`. The criterion holds in this economy only (log
utility, stationary endowments, one agent per generation).
-/
module

public import EconLean.Macro.OLG.Samuelson
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace Econ
namespace OLG
namespace Samuelson

open Filter Topology

variable (S : Samuelson)

/-! ### Pareto optimality and supporting prices -/

/-- `x` is **Pareto optimal**: it is feasible and no feasible allocation
Pareto-dominates it. -/
def IsParetoOptimal (x : Allocation) : Prop :=
  -- `IsFeasible` requires strictly positive consumption, including for the
  -- dominating allocation: log utility is `-∞` at zero, while `Real.log 0 = 0`.
  S.IsFeasible x ∧ ¬∃ y, S.IsFeasible y ∧ S.ParetoDominates y x

/-- The **supporting (marginal-rate-of-substitution) prices** of an
allocation, normalized by `p₀ = 1`: `p_{t+1} / p_t = β x.young t / x.old (t+1)`,
generation `t`'s marginal rate of substitution between its two dates. -/
def mrsPrice (x : Allocation) : ℕ → ℝ
  | 0 => 1
  | t + 1 => mrsPrice x t * (S.β * x.young t / x.old (t + 1))

theorem mrsPrice_zero (x : Allocation) : S.mrsPrice x 0 = 1 := rfl

theorem mrsPrice_pos {x : Allocation} (hx : S.IsFeasible x) : ∀ t, 0 < S.mrsPrice x t
  | 0 => by simp [mrsPrice]
  | t + 1 => by
    rw [mrsPrice]
    exact mul_pos (mrsPrice_pos hx t) (div_pos (mul_pos S.hβ (hx t).1) (hx (t + 1)).2.1)

/-- The price identity used throughout: `p_{t+1} x.old (t+1) = β x.young t p_t`. -/
theorem mrsPrice_succ_mul {x : Allocation} (hx : S.IsFeasible x) (t : ℕ) :
    S.mrsPrice x (t + 1) * x.old (t + 1) = S.β * x.young t * S.mrsPrice x t := by
  rw [mrsPrice, mul_assoc, div_mul_cancel₀ _ (hx (t + 1)).2.1.ne']
  ring

/-! ### Elementary bounds on `log` -/

theorem cass_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have e : a / b - 1 = (a - b) / b := by field_simp
  linarith

theorem cass_log_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ Real.log a - Real.log b := by
  have h := cass_log_le hb ha
  have e : (a - b) / a = -((b - a) / a) := by ring
  linarith

/-- Strict concavity of `log`, in the quantitative form used for the
efficiency direction. -/
theorem cass_log_curv {A d : ℝ} (hd : 0 ≤ d) (hdA : d < A) :
    Real.log (A - d) - Real.log A ≤ -(d / (2 * A)) - d / (2 * A - d) := by
  have hA : 0 < A := by linarith
  have h1 := cass_log_le (a := A - d) (b := A - d / 2) (by linarith) (by linarith)
  have h2 := cass_log_le (a := A - d / 2) (b := A) (by linarith) hA
  have hne : 2 * A - d ≠ 0 := by linarith
  have hne' : A - d / 2 ≠ 0 := by linarith
  have e1 : (A - d - (A - d / 2)) / (A - d / 2) = -(d / (2 * A - d)) := by
    field_simp; ring
  have e2 : (A - d / 2 - A) / A = -(d / (2 * A)) := by field_simp; ring
  linarith

/-! ### Efficiency when `∑ 1/p_t = ∞` -/

/-- One generation's first-order bookkeeping: if the old's gain `d'` at
`t + 1` compensates the young's loss `d` at `t` (with curvature), the value
`p · d` of the transfer grows at least quadratically. -/
theorem cass_step {a b β p p' d d' : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hd : 0 ≤ d) (hda : d < a) (hpp : p' * b = β * a * p)
    (h : d / (2 * a) + d / (2 * a - d) ≤ β * d' / b) :
    p * d + (p * d) ^ 2 / (4 * (p * a)) ≤ p' * d' := by
  have h2a : 0 < 2 * a - d := by linarith
  have e : p' * d' = a * p * (β * d' / b) := by
    rw [show a * p * (β * d' / b) = d' * (β * a * p) / b by ring, ← hpp]
    field_simp
  have h2 : a * p * (d / (2 * a) + d / (2 * a - d)) ≤ a * p * (β * d' / b) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  set r := d / (2 * a - d) with hrdef
  have hr' : r * (2 * a - d) = d := div_mul_cancel₀ _ h2a.ne'
  have hr0 : 0 ≤ r := by positivity
  have h4 : 2 * a * d + d ^ 2 ≤ 4 * a ^ 2 * r := by
    nlinarith [mul_nonneg (sq_nonneg d) hr0]
  have e1 : (p * d) ^ 2 / (4 * (p * a)) = p * d ^ 2 / (4 * a) := by field_simp
  have e2 : a * p * (d / (2 * a) + r) = p * d / 2 + a * p * r := by field_simp
  have h5 : p * d ^ 2 / (4 * a) ≤ a * p * r - p * d / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
  rw [e1]
  rw [e2] at h2
  linarith

/-- The telescoping bound: if `y ≥ x + x²/(4A)` then `1/x − 1/y ≥ 1/(8P)`
whenever `A, x ≤ P`. -/
theorem cass_inv_gap {x y A P : ℝ} (hx : 0 < x) (hA : 0 < A) (hAP : A ≤ P) (hxP : x ≤ P)
    (h : x + x ^ 2 / (4 * A) ≤ y) : 1 / (8 * P) ≤ 1 / x - 1 / y := by
  have hq : 0 ≤ x ^ 2 / (4 * A) := by positivity
  have hy : 0 < y := by linarith
  have hP : 0 < P := by linarith
  have h' : x ^ 2 ≤ (y - x) * (4 * A) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (by linarith : x ^ 2 / (4 * A) ≤ y - x)
    linarith
  rw [div_sub_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hyx : 0 ≤ y - x := by linarith
  rcases le_or_gt y (2 * x) with hle | hlt
  · have h1 := mul_le_mul_of_nonneg_left hAP hyx
    have h2 := mul_le_mul_of_nonneg_left hle hx.le
    nlinarith
  · have h1 := mul_lt_mul_of_pos_left hlt hP
    have h2 := mul_le_mul_of_nonneg_right hxP hy.le
    nlinarith

/-- **Balasko–Shell, efficiency direction.** An interior allocation that
exhausts the endowment at every date and whose supporting prices satisfy
`∑ 1/p_t = ∞` is Pareto optimal. -/
theorem isParetoOptimal_of_not_summable {x : Allocation} (hx : S.IsFeasible x)
    (hclear : ∀ t, x.young t + x.old t = S.ω₁ + S.ω₂)
    (hdiv : ¬Summable fun t => 1 / S.mrsPrice x t) : S.IsParetoOptimal x := by
  refine ⟨hx, ?_⟩
  rintro ⟨y, hy, hdom⟩
  set w := S.ω₁ + S.ω₂ with hw
  set p := S.mrsPrice x with hpdef
  set δ : ℕ → ℝ := fun t => y.old t - x.old t with hδ
  set v : ℕ → ℝ := fun t => p t * δ t with hv
  have hp : ∀ t, 0 < p t := S.mrsPrice_pos hx
  have hβ := S.hβ
  have hya : ∀ t, y.young t ≤ x.young t - δ t := fun t => by
    have := (hy t).2.2; have := hclear t; simp only [hδ]; linarith
  have hδa : ∀ t, δ t < x.young t := fun t => by linarith [hya t, (hy t).1]
  have hδw : ∀ t, δ t < w := fun t => by
    have := (hy t).2.2; have := (hy t).1; have := (hx t).2.1; simp only [hδ]; linarith
  have hxw : ∀ t, x.young t ≤ w := fun t => by have := (hx t).2.1; have := hclear t; linarith
  -- each generation's inequality
  have hgen : ∀ t, 0 ≤ δ t →
      (δ t / (2 * x.young t) + δ t / (2 * x.young t - δ t) ≤ S.β * δ (t + 1) / x.old (t + 1)) ∧
      (S.utility x t < S.utility y t →
        δ t / (2 * x.young t) + δ t / (2 * x.young t - δ t) < S.β * δ (t + 1) / x.old (t + 1)) := by
    intro t ht
    have hy1 : Real.log (y.young t) ≤ Real.log (x.young t - δ t) :=
      Real.log_le_log (hy t).1 (hya t)
    have hc := cass_log_curv ht (hδa t)
    have hb := cass_log_le (hy (t + 1)).2.1 (hx (t + 1)).2.1
    have hb' : S.β * (Real.log (y.old (t + 1)) - Real.log (x.old (t + 1))) ≤
        S.β * ((y.old (t + 1) - x.old (t + 1)) / x.old (t + 1)) :=
      mul_le_mul_of_nonneg_left hb hβ.le
    have e : S.β * δ (t + 1) / x.old (t + 1) =
        S.β * ((y.old (t + 1) - x.old (t + 1)) / x.old (t + 1)) := by
      simp only [hδ]; ring
    have key : S.utility y t - S.utility x t ≤
        -(δ t / (2 * x.young t)) - δ t / (2 * x.young t - δ t) +
          S.β * δ (t + 1) / x.old (t + 1) := by
      simp only [utility, logU]
      rw [e]
      linarith
    exact ⟨by have := hdom.2.1 t; linarith, fun hlt => by linarith⟩
  -- the value of the transfer grows
  have hstep : ∀ t, 0 ≤ δ t → v t + v t ^ 2 / (4 * (p t * x.young t)) ≤ v (t + 1) := by
    intro t ht
    exact cass_step (hx t).1 (hx (t + 1)).2.1 (hp t) ht (hδa t)
      (S.mrsPrice_succ_mul hx t) (hgen t ht).1
  have hnn : ∀ t, 0 ≤ δ t := by
    intro t
    induction t with
    | zero => simp only [hδ]; linarith [hdom.1]
    | succ t ih =>
      have h1 := hstep t ih
      have h2 : 0 ≤ v t := mul_nonneg (hp t).le ih
      have h3 : 0 ≤ v t ^ 2 / (4 * (p t * x.young t)) := by
        have := (hx t).1; have := hp t; positivity
      by_contra hneg
      have : p (t + 1) * δ (t + 1) < 0 := mul_neg_of_pos_of_neg (hp _) (not_le.mp hneg)
      simp only [hv] at h1 h2 h3
      linarith
  have hmono : ∀ t, v t ≤ v (t + 1) := fun t => by
    have h1 := hstep t (hnn t)
    have : 0 ≤ v t ^ 2 / (4 * (p t * x.young t)) := by
      have := (hx t).1; have := hp t; positivity
    linarith
  -- someone gains strictly, so some transfer is positive
  obtain ⟨k, hk⟩ : ∃ k, 0 < δ k := by
    rcases hdom.2.2 with h0 | ⟨t, ht⟩
    · exact ⟨0, by simp only [hδ]; linarith⟩
    · refine ⟨t + 1, ?_⟩
      have h1 := (hgen t (hnn t)).2 ht
      have h0 : 0 ≤ δ t / (2 * x.young t) + δ t / (2 * x.young t - δ t) := by
        have := (hx t).1; have := hδa t; have := hnn t
        have : 0 < 2 * x.young t - δ t := by linarith
        positivity
      by_contra hneg
      have : S.β * δ (t + 1) / x.old (t + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ.le (not_lt.mp hneg))
          (hx (t + 1)).2.1.le
      linarith
  have hvk : 0 < v k := mul_pos (hp k) hk
  have hvpos : ∀ n, v k ≤ v (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hmono (k + n))
  -- telescoping
  have hgap : ∀ n, 1 / (8 * (p (k + n) * w)) ≤ 1 / v (k + n) - 1 / v (k + n + 1) := by
    intro n
    have hv0 : 0 < v (k + n) := hvk.trans_le (hvpos n)
    have hA : 0 < p (k + n) * x.young (k + n) := mul_pos (hp _) (hx _).1
    refine cass_inv_gap hv0 hA (mul_le_mul_of_nonneg_left (hxw _) (hp _).le) ?_
      (hstep _ (hnn _))
    exact mul_le_mul_of_nonneg_left (hδw _).le (hp _).le
  have hsum : ∀ n, ∑ i ∈ Finset.range n, 1 / (8 * (p (k + i) * w)) ≤
      1 / v k - 1 / v (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hgap n
      rw [show k + (n + 1) = k + n + 1 by omega]
      linarith
  have hwpos : 0 < w := by have := (hx 0).1; have := hxw 0; linarith
  have hs : Summable fun i => 1 / (8 * (p (k + i) * w)) := by
    refine summable_of_sum_range_le (c := 1 / v k) (fun i => by have := hp (k + i); positivity)
      (fun n => (hsum n).trans ?_)
    have : 0 < 1 / v (k + n) := by have := hvk.trans_le (hvpos n); positivity
    linarith
  have hs' : Summable fun i => 1 / p (i + k) := by
    refine (hs.mul_left (8 * w)).congr fun i => ?_
    rw [add_comm i k]
    have := hp (k + i)
    field_simp
  exact hdiv ((summable_nat_add_iff k).mp hs')

/-! ### Inefficiency when `∑ 1/p_t < ∞` -/

/-- The exact balance identity behind the Pareto-improving transfer. -/
theorem cass_balance {a b β p p' u u' : ℝ} (hb : 0 < b) (hp : 0 < p)
    (hp' : 0 < p') (hu : 0 < u) (hu' : 0 < u') (hpp : p' * b = β * a * p)
    (huu : (u - u') * (β * a * p) = 1 + β) (hδ : 1 / (u * p) < a) :
    1 / (u * p) / (a - 1 / (u * p)) = β * (1 / (u' * p')) / (b + 1 / (u' * p')) := by
  have h1 : a - 1 / (u * p) ≠ 0 := by linarith
  have h2 : b + 1 / (u' * p') ≠ 0 := by have : 0 < 1 / (u' * p') := by positivity
                                        linarith
  rw [div_eq_div_iff h1 h2]
  have e1 : 1 / (u * p) * (b + 1 / (u' * p')) = (u' * (p' * b) + 1) / (u * u' * p * p') := by
    field_simp
  have e2 : β * (1 / (u' * p')) * (a - 1 / (u * p)) = (β * a * u * p - β) / (u * u' * p * p') := by
    field_simp
  rw [e1, e2]
  congr 1
  linear_combination u' * hpp - huu

/-- **Balasko–Shell, inefficiency direction.** If the supporting prices of an
interior allocation that exhausts the endowment satisfy `∑ 1/p_t < ∞`, and
the young's consumption is bounded away from zero, the allocation is not Pareto
optimal. -/
theorem not_isParetoOptimal_of_summable {x : Allocation} (hx : S.IsFeasible x) {m : ℝ} (hm : 0 < m)
    (hmy : ∀ t, m ≤ x.young t) (hs : Summable fun t => 1 / S.mrsPrice x t) :
    ¬S.IsParetoOptimal x := by
  rintro ⟨-, hno⟩
  apply hno
  set p := S.mrsPrice x with hpdef
  have hp : ∀ t, 0 < p t := S.mrsPrice_pos hx
  have hβ := S.hβ
  set c : ℕ → ℝ := fun t => (1 + S.β) / (S.β * x.young t * p t) with hcdef
  have hc0 : ∀ t, 0 < c t := fun t => by
    have := (hx t).1; have := hp t; simp only [hcdef]; positivity
  have hcs : Summable c := by
    refine Summable.of_nonneg_of_le (fun t => (hc0 t).le) (fun t => ?_)
      (hs.mul_left ((1 + S.β) / (S.β * m)))
    simp only [hcdef]
    rw [div_mul_div_comm, mul_one]
    have := hp t; have := hmy t
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hβ.le) (hp t).le
  set C := ∑' t, c t with hCdef
  have hC : 0 < C := hcs.tsum_pos (fun t => (hc0 t).le) 0 (hc0 0)
  have hcC : ∀ t, c t ≤ C := fun t => hcs.le_tsum t (fun j _ => (hc0 j).le)
  have hpart : ∀ n, ∑ i ∈ Finset.range n, c i ≤ C := fun n =>
    hcs.sum_le_tsum _ (fun j _ => (hc0 j).le)
  set u : ℕ → ℝ := fun t => 2 * C - ∑ i ∈ Finset.range t, c i with hudef
  have hu : ∀ t, C ≤ u t := fun t => by simp only [hudef]; linarith [hpart t]
  have hupos : ∀ t, 0 < u t := fun t => hC.trans_le (hu t)
  have hu_succ : ∀ t, u t - u (t + 1) = c t := fun t => by
    simp only [hudef, Finset.sum_range_succ]; ring
  set δ : ℕ → ℝ := fun t => 1 / (u t * p t) with hδdef
  have hδpos : ∀ t, 0 < δ t := fun t => by have := hupos t; have := hp t; positivity
  have hδa : ∀ t, δ t < x.young t := fun t => by
    have ha := (hx t).1
    have hcm : c t * (S.β * x.young t * p t) = 1 + S.β := by
      simp only [hcdef]; exact div_mul_cancel₀ _ (by have := hp t; positivity)
    have hcu : c t ≤ u t := (hcC t).trans (hu t)
    have h1 : 1 + S.β ≤ u t * (S.β * x.young t * p t) := by
      rw [← hcm]; exact mul_le_mul_of_nonneg_right hcu (by have := hp t; positivity)
    simp only [hδdef]
    rw [div_lt_iff₀ (by have := hupos t; have := hp t; positivity)]
    nlinarith
  refine ⟨⟨fun t => x.young t - δ t, fun t => x.old t + δ t⟩, fun t => ?_, ?_⟩
  · refine ⟨by simp only; linarith [hδa t], by simp only; linarith [(hx t).2.1, hδpos t], ?_⟩
    simp only
    linarith [(hx t).2.2]
  · have hgain : ∀ t, S.utility x t ≤
        S.utility ⟨fun t => x.young t - δ t, fun t => x.old t + δ t⟩ t := by
      intro t
      simp only [utility, logU]
      have ha := (hx t).1
      have hb := (hx (t + 1)).2.1
      have hd' := hδpos (t + 1)
      have h1 := cass_log_ge (a := x.young t - δ t) (b := x.young t) (by linarith [hδa t]) ha
      have h2 := cass_log_ge (a := x.old (t + 1) + δ (t + 1)) (b := x.old (t + 1))
        (by linarith) hb
      have hbal := cass_balance hb (hp t) (hp (t + 1)) (hupos t) (hupos (t + 1))
        (S.mrsPrice_succ_mul hx t)
        (by rw [hu_succ t]; simp only [hcdef]
            exact div_mul_cancel₀ _ (by have := hp t; positivity)) (hδa t)
      have e1 : (x.young t - δ t - x.young t) / (x.young t - δ t) =
          -(δ t / (x.young t - δ t)) := by ring
      have e2 : (x.old (t + 1) + δ (t + 1) - x.old (t + 1)) / (x.old (t + 1) + δ (t + 1)) =
          δ (t + 1) / (x.old (t + 1) + δ (t + 1)) := by ring
      rw [e1] at h1
      rw [e2] at h2
      have h2' := mul_le_mul_of_nonneg_left h2 hβ.le
      have e3 : S.β * (δ (t + 1) / (x.old (t + 1) + δ (t + 1))) =
          δ t / (x.young t - δ t) := by
        simp only [hδdef] at hbal ⊢
        rw [hbal]; ring
      linarith
    refine ⟨?_, hgain, Or.inl ?_⟩
    · simp only; linarith [hδpos 0]
    · simp only; linarith [hδpos 0]

/-- **The Cass–Balasko–Shell criterion.** An interior allocation that
exhausts the endowment at every date, with young consumption bounded away from
zero, is Pareto optimal iff the sum of the reciprocals of its supporting
prices diverges. -/
theorem isParetoOptimal_iff_not_summable {x : Allocation} (hx : S.IsFeasible x)
    (hclear : ∀ t, x.young t + x.old t = S.ω₁ + S.ω₂) {m : ℝ} (hm : 0 < m)
    (hmy : ∀ t, m ≤ x.young t) :
    S.IsParetoOptimal x ↔ ¬Summable fun t => 1 / S.mrsPrice x t :=
  ⟨fun h hs => S.not_isParetoOptimal_of_summable hx hm hmy hs h,
    S.isParetoOptimal_of_not_summable hx hclear⟩

/-! ### Competitive equilibria -/

/-- A **competitive (Walrasian, date-price) equilibrium** with date prices `q`
and nonnegative outside money `M` (in units of the `q` numéraire):
prices are positive; the initial old hold nominal claims `M ≥ 0` and spend
them with their endowment, `q₀ x.old 0 = q₀ ω₂ + M`; markets clear at every
date; and each generation's bundle is affordable on its lifetime budget and
maximizes `log c₁ + β log c₂` over all affordable positive bundles. -/
def IsWalrasEquilibrium (q : ℕ → ℝ) (M : ℝ) (x : Allocation) : Prop :=
  (∀ t, 0 < q t) ∧ 0 ≤ M ∧
    (∀ t, 0 < x.young t ∧ 0 < x.old t ∧ x.young t + x.old t = S.ω₁ + S.ω₂) ∧
    q 0 * x.old 0 = q 0 * S.ω₂ + M ∧
    (∀ t, q t * x.young t + q (t + 1) * x.old (t + 1) ≤ q t * S.ω₁ + q (t + 1) * S.ω₂) ∧
    ∀ t c₁ c₂, 0 < c₁ → 0 < c₂ →
      q t * c₁ + q (t + 1) * c₂ ≤ q t * S.ω₁ + q (t + 1) * S.ω₂ → logU S.β c₁ c₂ ≤ S.utility x t

/-- First-order condition of the log household: an interior optimum on a
budget line satisfies `q' b = β q a`. -/
theorem foc_of_optimal {β q q' a b I : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : q * a + q' * b ≤ I)
    (hopt : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → q * c₁ + q' * c₂ ≤ I → logU β c₁ c₂ ≤ logU β a b) :
    q' * b = β * q * a := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a - s * q' := by
    have : Tendsto (fun s : ℝ => a - s * q') (𝓝 0) (𝓝 (a - 0 * q')) :=
      ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0)
    exact this.eventually (lt_mem_nhds (by simpa using ha))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < b + s * q := by
    have : Tendsto (fun s : ℝ => b + s * q) (𝓝 0) (𝓝 (b + 0 * q)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0)
    exact this.eventually (lt_mem_nhds (by simpa using hb))
  have hmax : IsLocalMax (fun s : ℝ => Real.log (a - s * q') + β * Real.log (b + s * q)) 0 := by
    filter_upwards [h1, h2] with s hs1 hs2
    have := hopt _ _ hs1 hs2 (by linarith)
    simpa [logU] using this
  have hd1 : HasDerivAt (fun s : ℝ => a - s * q') (-q') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q').const_sub a
  have hd2 : HasDerivAt (fun s : ℝ => b + s * q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add b
  have hd := (hd1.log (by simp; exact ha.ne')).add ((hd2.log (by simp; exact hb.ne')).const_mul β)
  have h0 := hmax.hasDerivAt_eq_zero hd
  simp only [zero_mul, sub_zero, add_zero] at h0
  field_simp at h0
  linarith

/-- An interior optimum exhausts the budget. -/
theorem budget_binds {β q q' a b I : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : q * a + q' * b ≤ I)
    (hopt : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → q * c₁ + q' * c₂ ≤ I → logU β c₁ c₂ ≤ logU β a b) :
    q * a + q' * b = I := by
  by_contra hne
  have hlt : q * a + q' * b < I := lt_of_le_of_ne hab hne
  set ε := (I - (q * a + q' * b)) / q
  have hε : 0 < ε := div_pos (by linarith) hq
  have := hopt (a + ε) b (by linarith) hb (by
    simp only [ε]; rw [mul_add, mul_div_cancel₀ _ hq.ne']; linarith)
  simp only [logU] at this
  have := Real.log_lt_log ha (by linarith : a < a + ε)
  linarith

/-- Conversely, the first-order condition and an exhausted budget make an
interior bundle optimal. -/
theorem optimal_of_foc {β q q' a b c₁ c₂ : ℝ} (hβ0 : 0 ≤ β) (hq : 0 < q) (ha : 0 < a)
    (hb : 0 < b) (hfoc : q' * b = β * q * a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbud : q * c₁ + q' * c₂ ≤ q * a + q' * b) : logU β c₁ c₂ ≤ logU β a b := by
  have hβ : β = q' * b / (q * a) := by field_simp; linarith
  have h1 := cass_log_le hc₁ ha
  have h2 := cass_log_le hc₂ hb
  have h2' := mul_le_mul_of_nonneg_left h2 hβ0
  have key : (c₁ - a) / a + β * ((c₂ - b) / b) = (q * (c₁ - a) + q' * (c₂ - b)) / (q * a) := by
    rw [hβ]; field_simp
  have : (q * (c₁ - a) + q' * (c₂ - b)) / (q * a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp only [logU]
  linarith

/-- **Equilibrium prices are the supporting prices:** `q_t = q_0 p_t`. -/
theorem price_eq_of_isWalrasEquilibrium {q : ℕ → ℝ} {M : ℝ} {x : Allocation}
    (h : S.IsWalrasEquilibrium q M x) (t : ℕ) : q t = q 0 * S.mrsPrice x t := by
  obtain ⟨hq, -, hx, -, hbud, hopt⟩ := h
  induction t with
  | zero => simp [mrsPrice]
  | succ t ih =>
    have hfoc := foc_of_optimal (hx t).1 (hx (t + 1)).2.1 (hbud t)
      (fun c₁ c₂ h1 h2 h3 => hopt t c₁ c₂ h1 h2 h3)
    rw [mrsPrice, ← mul_assoc, ← ih]
    have := (hx (t + 1)).2.1
    field_simp
    linarith

theorem IsWalrasEquilibrium.isFeasible {q : ℕ → ℝ} {M : ℝ} {x : Allocation}
    (h : S.IsWalrasEquilibrium q M x) : S.IsFeasible x := fun t =>
  ⟨(h.2.2.1 t).1, (h.2.2.1 t).2.1, (h.2.2.1 t).2.2.le⟩

/-- In equilibrium the young consume at least `ω₁ / (1 + β)`. -/
theorem young_ge_of_isWalrasEquilibrium {q : ℕ → ℝ} {M : ℝ} {x : Allocation}
    (h : S.IsWalrasEquilibrium q M x) (t : ℕ) : S.ω₁ / (1 + S.β) ≤ x.young t := by
  obtain ⟨hq, -, hx, -, hbud, hopt⟩ := h
  have hfoc := foc_of_optimal (hx t).1 (hx (t + 1)).2.1 (hbud t)
    (fun c₁ c₂ h1 h2 h3 => hopt t c₁ c₂ h1 h2 h3)
  have hbind := budget_binds (hq t) (hx t).1 (hx (t + 1)).2.1 (hbud t)
    (fun c₁ c₂ h1 h2 h3 => hopt t c₁ c₂ h1 h2 h3)
  have hβ := S.hβ
  have h2 := S.hω₂
  rw [div_le_iff₀ (by linarith)]
  have hqt := hq t
  have : q t * S.ω₁ ≤ q t * (x.young t * (1 + S.β)) := by
    nlinarith [hq (t + 1)]
  exact le_of_mul_le_mul_left this hqt

/-- **The Cass criterion for competitive equilibria.** A competitive
equilibrium allocation of the Samuelson economy is Pareto optimal iff the sum
of the reciprocals of the equilibrium date prices diverges. -/
theorem cass_criterion {q : ℕ → ℝ} {M : ℝ} {x : Allocation} (h : S.IsWalrasEquilibrium q M x) :
    S.IsParetoOptimal x ↔ ¬Summable fun t => 1 / q t := by
  have hq0 : 0 < q 0 := h.1 0
  have hβ := S.hβ
  rw [S.isParetoOptimal_iff_not_summable h.isFeasible (fun t => (h.2.2.1 t).2.2)
    (div_pos S.hω₁ (by linarith)) (S.young_ge_of_isWalrasEquilibrium h)]
  have e : (fun t => 1 / q t) = fun t => (1 / q 0) * (1 / S.mrsPrice x t) := by
    funext t
    rw [S.price_eq_of_isWalrasEquilibrium h t]
    field_simp
  rw [e, summable_mul_left_iff (by positivity)]

/-! ### Autarky and the golden rule -/

theorem mrsPrice_stationary {x : Allocation} {a b : ℝ} (hya : ∀ t, x.young t = a)
    (hob : ∀ t, x.old t = b) (t : ℕ) : S.mrsPrice x t = (S.β * a / b) ^ t := by
  induction t with
  | zero => simp [mrsPrice]
  | succ t ih => rw [mrsPrice, ih, hya, hob, pow_succ]

/-- **Autarky is a competitive equilibrium** (without money), at date prices
`q_t = (β ω₁ / ω₂)^t`. -/
theorem autarky_isWalrasEquilibrium :
    S.IsWalrasEquilibrium (fun t => (S.β * S.ω₁ / S.ω₂) ^ t) 0 S.autarky := by
  have hβ := S.hβ; have h1 := S.hω₁; have h2 := S.hω₂
  refine ⟨fun t => by positivity, le_rfl, fun t => ⟨h1, h2, rfl⟩, by simp [autarky],
    fun t => le_rfl, fun t c₁ c₂ hc₁ hc₂ hbud => ?_⟩
  refine optimal_of_foc hβ.le (by positivity) h1 h2 ?_ hc₁ hc₂ hbud
  simp only [autarky]; rw [pow_succ]; field_simp

/-- **Autarky is Pareto optimal iff `β ω₁ ≤ ω₂`** (the classical case). In
Samuelson's case `ω₂ < β ω₁` it is not. -/
theorem autarky_isParetoOptimal_iff : S.IsParetoOptimal S.autarky ↔ S.β * S.ω₁ ≤ S.ω₂ := by
  have hβ := S.hβ; have h1 := S.hω₁; have h2 := S.hω₂
  rw [S.isParetoOptimal_iff_not_summable S.autarky_feasible (fun _ => rfl) h1 (fun _ => le_rfl)]
  have e : (fun t => 1 / S.mrsPrice S.autarky t) = fun t => (S.ω₂ / (S.β * S.ω₁)) ^ t := by
    funext t
    rw [S.mrsPrice_stationary (a := S.ω₁) (b := S.ω₂) (fun _ => rfl) (fun _ => rfl), one_div,
      ← inv_pow, inv_div]
  rw [e, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
    abs_of_pos (by positivity), not_lt, one_le_div (by positivity)]

/-- **The golden rule is always Pareto optimal.** -/
theorem golden_isParetoOptimal : S.IsParetoOptimal S.golden := by
  have hβ := S.hβ; have h1 := S.hω₁; have h2 := S.hω₂
  have hpos : 0 < (S.ω₁ + S.ω₂) / (1 + S.β) := by positivity
  refine S.isParetoOptimal_of_not_summable S.golden_feasible (fun t => ?_) ?_
  · simp only [golden]; field_simp
  · have e : (fun t => 1 / S.mrsPrice S.golden t) = fun _ => 1 := by
      funext t
      rw [S.mrsPrice_stationary (a := (S.ω₁ + S.ω₂) / (1 + S.β))
        (b := S.β * (S.ω₁ + S.ω₂) / (1 + S.β)) (fun _ => rfl) (fun _ => rfl)]
      have : S.β * ((S.ω₁ + S.ω₂) / (1 + S.β)) / (S.β * (S.ω₁ + S.ω₂) / (1 + S.β)) = 1 := by
        field_simp
      rw [this, one_pow, div_one]
    rw [e]
    intro hs
    have : Summable fun t : ℕ => (1 : ℝ) ^ t := by simpa using hs
    rw [summable_geometric_iff_norm_lt_one] at this
    simp at this

/-- When `ω₂ ≤ β ω₁`, the golden rule is a competitive equilibrium at
constant prices with outside money `M = β (ω₁ + ω₂)/(1 + β) − ω₂ ≥ 0`. -/
theorem golden_isWalrasEquilibrium (h : S.ω₂ ≤ S.β * S.ω₁) :
    S.IsWalrasEquilibrium (fun _ => 1) (S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂) S.golden := by
  have hβ := S.hβ; have h1 := S.hω₁; have h2 := S.hω₂
  have hb1 : 0 < 1 + S.β := by linarith
  have hclear : (S.ω₁ + S.ω₂) / (1 + S.β) + S.β * (S.ω₁ + S.ω₂) / (1 + S.β) = S.ω₁ + S.ω₂ := by
    field_simp
  refine ⟨fun _ => one_pos, ?_, fun t => ⟨by simp only [golden]; positivity,
    by simp only [golden]; positivity, by simp only [golden]; exact hclear⟩,
    by simp [golden], fun t => by simp only [golden, one_mul]; linarith, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hb1]; nlinarith
  · intro t c₁ c₂ hc₁ hc₂ hbud
    refine optimal_of_foc (q' := 1) hβ.le one_pos (by simp only [golden]; positivity)
      (by simp only [golden]; positivity) ?_ hc₁ hc₂ ?_
    · simp only [golden]; ring
    · simp only [golden, one_mul] at hbud ⊢; linarith

/-- **The golden rule is a competitive equilibrium (with nonnegative outside
money) at some prices iff `ω₂ ≤ β ω₁`.** -/
theorem golden_isWalrasEquilibrium_iff :
    (∃ q M, S.IsWalrasEquilibrium q M S.golden) ↔ S.ω₂ ≤ S.β * S.ω₁ := by
  have hβ := S.hβ; have h1 := S.hω₁; have h2 := S.hω₂
  have hb1 : 0 < 1 + S.β := by linarith
  constructor
  · rintro ⟨q, M, hq, hM, -, h0, -⟩
    have hq0 := hq 0
    have : S.ω₂ ≤ S.golden.old 0 := by
      by_contra hh
      have := mul_lt_mul_of_pos_left (not_le.mp hh) hq0
      linarith
    simp only [golden] at this
    rw [le_div_iff₀ hb1] at this
    nlinarith
  · intro h
    exact ⟨_, _, S.golden_isWalrasEquilibrium h⟩

/-- **Link to `Samuelson.lean`:** a stationary monetary equilibrium with money
`M` and price level `p` is a competitive equilibrium in the sense of
`IsWalrasEquilibrium`, with constant date prices and real outside money `M / p`. -/
theorem isWalrasEquilibrium_of_isMonetaryEquilibrium {M p : ℝ}
    (h : S.IsMonetaryEquilibrium M p) :
    S.IsWalrasEquilibrium (fun _ => 1) (M / p) (S.monetaryAllocation M p) := by
  have hM := h.1
  obtain ⟨hlt, -⟩ := (S.isMonetaryEquilibrium_iff hM).1 h
  have heq := (S.monetaryEquilibrium_eq_golden_and_dominates hM h).1
  have hM' : M / p = S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂ := by
    have := congrArg (fun z : Allocation => z.old 0) heq
    simp only [monetaryAllocation, golden] at this
    linarith
  rw [heq, hM']
  exact S.golden_isWalrasEquilibrium hlt.le

/-- **Samuelson's case, completed.** When the young want to save
(`ω₂ < β ω₁`), the nonmonetary equilibrium (autarky) is inefficient while the
golden-rule monetary equilibrium, with strictly positive outside money, is
Pareto optimal. -/
theorem samuelson_case (h : S.ω₂ < S.β * S.ω₁) :
    S.IsWalrasEquilibrium (fun t => (S.β * S.ω₁ / S.ω₂) ^ t) 0 S.autarky ∧
      ¬S.IsParetoOptimal S.autarky ∧
      0 < S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂ ∧
      S.IsWalrasEquilibrium (fun _ => 1) (S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂) S.golden ∧
      S.IsParetoOptimal S.golden := by
  have hβ := S.hβ
  refine ⟨S.autarky_isWalrasEquilibrium, fun hpo => ?_, ?_, S.golden_isWalrasEquilibrium h.le,
    S.golden_isParetoOptimal⟩
  · have := (S.autarky_isParetoOptimal_iff).mp hpo; linarith
  · rw [sub_pos, lt_div_iff₀ (by linarith)]; nlinarith

end Samuelson
end OLG
end Econ
