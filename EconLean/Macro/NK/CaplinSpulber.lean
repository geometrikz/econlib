/-
# Caplin–Spulber: state-dependent pricing and money neutrality

Caplin and Spulber (1987), "Menu Costs and the Neutrality of Money", QJE;
Romer, *Advanced Macroeconomics* (menu-cost chapter).

**Setting.** A discrete version of the model. Log money rises along an
arbitrary nondecreasing path on a grid of step `δ > 0`: in period `t` it
rises by `k_t ∈ ℕ` steps (`money`). `N ≥ 1` firms follow a one-sided
`(s, S)` rule in their relative price `x = p − m`: each step of money
growth erodes `x` by `δ`; a firm whose relative price would reach `s`
resets it to `S = s + N δ` (`ssStep`), so realized relative prices lie in
`(s, S]`. Within a period money rises continuously through its `k_t`
steps, so the rule is applied at each step (`stepK`). Initially relative prices are spread uniformly
over the grid `{s + δ, s + 2δ, …, s + N δ}`, one firm per grid point
(`IsGrid`; any assignment of firms to points).

**Results.**
* `grid_step`, `grid_stepK`, `grid_path`: the uniform cross-section is
  invariant under the `(s, S)` rule, in every period, for every money
  path.
* `sum_grid`: the average relative price is always `s + δ (N + 1)/2`.
* `neutrality`: for **every** nondecreasing money path, the log price
  level `p̄_t = m_t + avg x` rises one-for-one with money and output
  `y_t = m_t − p̄_t` is constant: money is neutral in aggregate.
* `sticky_or_reset`: yet individual prices are sticky: at each step
  exactly one firm (the one at the bottom of the band) changes its nominal
  price, raising it by `S − s = N δ`; for `N ≥ 2` all others keep theirs.
  Within a period of `k_t > N` steps a firm may reset more than once,
  consistent with a continuous money path.

**Deviations.** A discrete grid of relative prices and money increments
that are whole grid steps, instead of Caplin–Spulber's continuous uniform
distribution and continuous monotone money paths; output is the reduced
form `y = m − p̄`. The neutrality depends on the uniform cross-section and on
money only growing (one-sided rule), as in the original.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace CaplinSpulber

open Finset

structure Params where
  N : ℕ
  s : ℝ
  δ : ℝ
  hN : 0 < N
  hδ : 0 < δ

namespace Params
variable (P : Params)

/-- The return point. -/
def S : ℝ := P.s + P.N * P.δ

/-- One period of the `(s, S)` rule on relative prices. -/
def ssStep (x : Fin P.N → ℝ) (i : Fin P.N) : ℝ :=
  if P.s < x i - P.δ then x i - P.δ else P.S

/-- The uniform cross-section: one firm at each grid point. -/
def IsGrid (x : Fin P.N → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin P.N), ∀ i, x i = P.s + P.δ * ((σ i : ℕ) + 1)

private theorem finRotate_symm_val {n : ℕ} (k : Fin n) :
    (((finRotate n).symm k : Fin n) : ℕ) = if (k : ℕ) = 0 then n - 1 else k - 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  set j := (finRotate (n + 1)).symm k
  have hj : finRotate (n + 1) j = k := by simp [j]
  have hv := congrArg Fin.val hj
  rw [coe_finRotate] at hv
  have hjlt := j.isLt
  by_cases hl : j = Fin.last n
  · rw [ite_eq_left hl] at hv
    have : (j : ℕ) = n := by rw [hl]; rfl
    rw [← hv]; simp [this]
  · rw [ite_eq_right hl] at hv
    rw [← hv]; simp

/-- **The uniform cross-section is invariant.** -/
theorem grid_step {x : Fin P.N → ℝ} (hx : P.IsGrid x) : P.IsGrid (P.ssStep x) := by
  obtain ⟨σ, hσ⟩ := hx
  refine ⟨σ.trans (finRotate P.N).symm, fun i => ?_⟩
  simp only [Equiv.trans_apply, finRotate_symm_val]
  unfold ssStep
  rw [hσ i]
  have hδ := P.hδ
  by_cases h0 : ((σ i : Fin P.N) : ℕ) = 0
  · rw [ite_eq_right, ite_eq_left h0]
    · unfold S
      have : ((P.N - 1 : ℕ) : ℝ) + 1 = P.N := by
        have := P.hN; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; ring
    · rw [h0]; push_cast; linarith
  · have hpos : 1 ≤ ((σ i : Fin P.N) : ℕ) := Nat.one_le_iff_ne_zero.2 h0
    rw [ite_eq_left, ite_eq_right h0]
    · rw [Nat.cast_sub hpos]; push_cast; ring
    · have : (1 : ℝ) ≤ ((σ i : Fin P.N) : ℕ) := by exact_mod_cast hpos
      nlinarith

/-- One period in which money rises by `k` grid steps: within the period
money rises continuously, so the `(s, S)` rule is applied at each step. -/
def stepK (k : ℕ) (x : Fin P.N → ℝ) : Fin P.N → ℝ := P.ssStep^[k] x

theorem grid_stepK {x : Fin P.N → ℝ} (hx : P.IsGrid x) (k : ℕ) : P.IsGrid (P.stepK k x) := by
  induction k with
  | zero => exact hx
  | succ n ih => simp only [stepK, Function.iterate_succ_apply']; exact P.grid_step ih

/-- The path of relative prices under a money path that rises by `k t`
grid steps in period `t`. -/
def path (k : ℕ → ℕ) (x0 : Fin P.N → ℝ) : ℕ → Fin P.N → ℝ
  | 0 => x0
  | t + 1 => P.stepK (k t) (path k x0 t)

theorem grid_path (k : ℕ → ℕ) {x0 : Fin P.N → ℝ} (h : P.IsGrid x0) (t : ℕ) :
    P.IsGrid (P.path k x0 t) := by
  induction t with
  | zero => exact h
  | succ n ih => exact P.grid_stepK ih _

/-- **The average relative price on the grid.** -/
theorem sum_grid {x : Fin P.N → ℝ} (hx : P.IsGrid x) :
    (∑ i, x i) / P.N = P.s + P.δ * ((P.N : ℝ) + 1) / 2 := by
  obtain ⟨σ, hσ⟩ := hx
  have hN : (P.N : ℝ) ≠ 0 := by exact_mod_cast P.hN.ne'
  have hsum : ∑ i, x i = ∑ i : Fin P.N, (P.s + P.δ * ((i : ℕ) + 1)) := by
    rw [show (∑ i, x i) = ∑ i, (P.s + P.δ * ((σ i : ℕ) + 1)) from sum_congr rfl fun i _ => hσ i]
    exact Equiv.sum_comp σ (fun j : Fin P.N => P.s + P.δ * ((j : ℕ) + 1))
  have hg : ∑ i : Fin P.N, ((i : ℕ) : ℝ) = (P.N : ℝ) * ((P.N : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) P.N]
    have := Finset.sum_range_id_mul_two P.N
    have h2 : ((∑ i ∈ range P.N, i : ℕ) : ℝ) * 2 = (P.N : ℝ) * ((P.N : ℝ) - 1) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) this
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub (by have := P.hN; omega)]; push_cast; ring
    push_cast at h2; linarith
  rw [hsum, sum_add_distrib, ← mul_sum, sum_add_distrib, hg]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp; ring

/-- Log money: `m_t = m₀ + δ · (k 0 + ⋯ + k (t−1))`, any nondecreasing path
on the grid. -/
def money (m0 : ℝ) (k : ℕ → ℕ) (t : ℕ) : ℝ := m0 + P.δ * ∑ u ∈ range t, (k u : ℝ)

/-- Log price level `p̄_t = m_t + avg x_t`. -/
def priceLevel (m0 : ℝ) (k : ℕ → ℕ) (x0 : Fin P.N → ℝ) (t : ℕ) : ℝ :=
  P.money m0 k t + (∑ i, P.path k x0 t i) / P.N

/-- Output `y_t = m_t − p̄_t`. -/
def output (m0 : ℝ) (k : ℕ → ℕ) (x0 : Fin P.N → ℝ) (t : ℕ) : ℝ :=
  P.money m0 k t - P.priceLevel m0 k x0 t

/-- **Aggregate money neutrality for any nondecreasing money path**: the
price level rises one-for-one with money and output is constant. -/
theorem neutrality (m0 : ℝ) (k : ℕ → ℕ) {x0 : Fin P.N → ℝ} (h : P.IsGrid x0) (t : ℕ) :
    P.priceLevel m0 k x0 (t + 1) - P.priceLevel m0 k x0 t =
        P.money m0 k (t + 1) - P.money m0 k t ∧
      P.output m0 k x0 t = -(P.s + P.δ * ((P.N : ℝ) + 1) / 2) := by
  unfold output priceLevel
  rw [P.sum_grid (P.grid_path k h t), P.sum_grid (P.grid_path k h (t + 1))]
  constructor <;> ring

/-- **Individual prices are sticky**: in a one-step period, exactly one firm
changes its nominal price `m + x`, raising it by `S − s = N δ`; all others
keep their nominal price. -/
theorem sticky_or_reset (m : ℝ) {x : Fin P.N → ℝ} (hx : P.IsGrid x) :
    (∃! i, (m + P.δ) + P.ssStep x i ≠ m + x i) ∧
      ∀ i, (m + P.δ) + P.ssStep x i = m + x i ∨
        (m + P.δ) + P.ssStep x i = m + x i + P.N * P.δ := by
  obtain ⟨σ, hσ⟩ := hx
  have hδ := P.hδ
  have hNδ : (P.N : ℝ) * P.δ ≠ 0 := mul_ne_zero (by exact_mod_cast P.hN.ne') hδ.ne'
  -- firm `i` resets iff it is at the bottom grid point
  have key : ∀ i, ((σ i : Fin P.N) : ℕ) = 0 →
      (m + P.δ) + P.ssStep x i = m + x i + P.N * P.δ := by
    intro i h0
    unfold ssStep; rw [hσ i, h0, ite_eq_right (by push_cast; linarith)]; unfold S; push_cast; ring
  have key' : ∀ i, ((σ i : Fin P.N) : ℕ) ≠ 0 → (m + P.δ) + P.ssStep x i = m + x i := by
    intro i h0
    have : (1 : ℝ) ≤ ((σ i : Fin P.N) : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    unfold ssStep; rw [ite_eq_left (by rw [hσ i]; nlinarith)]; ring
  set i0 := σ.symm ⟨0, P.hN⟩
  have hi0 : ((σ i0 : Fin P.N) : ℕ) = 0 := by simp [i0]
  refine ⟨⟨i0, by show _ ≠ _; rw [key i0 hi0]; intro h; exact hNδ (by linarith), fun j hj => ?_⟩, fun i => ?_⟩
  · by_contra hne
    have : ((σ j : Fin P.N) : ℕ) ≠ 0 := by
      intro h0
      apply hne
      apply σ.injective
      ext; rw [h0, hi0]
    exact hj (key' j this)
  · by_cases h0 : ((σ i : Fin P.N) : ℕ) = 0
    · exact Or.inr (key i h0)
    · exact Or.inl (key' i h0)

end Params
end CaplinSpulber
end Econ

end
