/-
# Monopoly pricing: monotone comparative statics without concavity

The monotone-argmax theory is Topkis (1998), *Supermodularity and Complementarity*, §2.8, and
Milgrom and Shannon (1994); the monopoly application is standard (Vives 1999, *Oligopoly
Pricing*, Ch. 2; Amir 2005, *Supermodularity and Complementarity in Economics*). A monopolist
sets a price `p` from a finite grid `S` facing a nonincreasing demand `D` (no continuity,
concavity or differentiability) and constant marginal cost `c`: profit is `(p − c) · D p`.

* `monopolyProfitPC_increasingDiff`: profit has increasing differences in `(p, c)`, because
  `(p − c') D p − (p − c) D p = (c − c') D p` is nondecreasing in `p` when `c ≤ c'`.
* `monopoly_price_mono_cost`: the greatest and the least profit-maximizing grid prices are
  nondecreasing in marginal cost.
* `monopoly_price_mono_cap`: they are also nondecreasing in a price cap `k` (the grid truncated
  at `k`), jointly with cost.

The theorems need neither `D ≥ 0` nor `c ≥ 0`; they hold for any nonincreasing `D`.
-/
module

public import EconLean.Foundations.MonotoneCSJoint

@[expose] public section

namespace Econ

open Finset

/-- Monopoly profit at price `p` with constant marginal cost `c` and demand `D`. -/
def monopolyProfitPC (D : ℝ → ℝ) (p c : ℝ) : ℝ := (p - c) * D p

/-- Profit has increasing differences in price and marginal cost when demand is
nonincreasing. -/
theorem monopolyProfitPC_increasingDiff {D : ℝ → ℝ} (hD : Antitone D) :
    IncreasingDiff (monopolyProfitPC D) := by
  intro p p' hp c c' hc
  have := hD hp
  simp only [monopolyProfitPC]
  nlinarith

/-- **The monopoly price rises with marginal cost** (on any finite price grid, for any
nonincreasing demand): both the greatest and the least optimal prices are nondecreasing. -/
theorem monopoly_price_mono_cost {D : ℝ → ℝ} (hD : Antitone D) {S : Finset ℝ}
    (hS : S.Nonempty) {c c' : ℝ} (hc : c ≤ c') :
    (argmaxOn (monopolyProfitPC D) c S).max' (argmaxOn_nonempty _ c hS) ≤
        (argmaxOn (monopolyProfitPC D) c' S).max' (argmaxOn_nonempty _ c' hS) ∧
      (argmaxOn (monopolyProfitPC D) c S).min' (argmaxOn_nonempty _ c hS) ≤
        (argmaxOn (monopolyProfitPC D) c' S).min' (argmaxOn_nonempty _ c' hS) :=
  have hsc := singleCrossing_of_increasingDiff (monopolyProfitPC_increasingDiff hD)
  ⟨greatest_argmax_mono hsc hS hc, least_argmax_mono hsc hS hc⟩

lemma restrictLE_nonempty_mono {S : Finset ℝ} {k k' : ℝ} (hne : (S.filter (· ≤ k)).Nonempty)
    (hk : k ≤ k') : (S.filter (· ≤ k')).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  rw [mem_filter] at hx
  exact ⟨x, mem_filter.2 ⟨hx.1, hx.2.trans hk⟩⟩

/-- **The monopoly price rises with a price cap and with cost**: with the grid `S` truncated
at caps `k ≤ k'` (both leaving some admissible price) and costs `c ≤ c'`, the greatest and the
least optimal prices are nondecreasing. -/
theorem monopoly_price_mono_cap {D : ℝ → ℝ} (hD : Antitone D) (S : Finset ℝ) {k k' c c' : ℝ}
    (hne : (S.filter (· ≤ k)).Nonempty) (hk : k ≤ k') (hc : c ≤ c') :
    (argmaxOn (monopolyProfitPC D) c (S.filter (· ≤ k))).max' (argmaxOn_nonempty _ c hne) ≤
        (argmaxOn (monopolyProfitPC D) c' (S.filter (· ≤ k'))).max'
          (argmaxOn_nonempty _ c' (restrictLE_nonempty_mono hne hk)) ∧
      (argmaxOn (monopolyProfitPC D) c (S.filter (· ≤ k))).min' (argmaxOn_nonempty _ c hne) ≤
        (argmaxOn (monopolyProfitPC D) c' (S.filter (· ≤ k'))).min'
          (argmaxOn_nonempty _ c' (restrictLE_nonempty_mono hne hk)) :=
  have hsc := singleCrossing_of_increasingDiff (monopolyProfitPC_increasingDiff hD)
  have hne' := restrictLE_nonempty_mono hne hk
  ⟨greatest_argmax_mono_joint hsc hne hne' (restrictLE_strongSetLE S hk) hc,
    least_argmax_mono_joint hsc hne hne' (restrictLE_strongSetLE S hk) hc⟩

/-! ### Witness -/

/-- A step-demand example (discontinuous demand: `4` units up to price `1`, `1` unit up to
price `3`, none above). On the grid `{1, 3}` the optimal price is `1` at zero cost and jumps to
`3` at cost `9/10`. -/
noncomputable def stepDemand (p : ℝ) : ℝ := if p ≤ 1 then 4 else if p ≤ 3 then 1 else 0

lemma stepDemand_antitone : Antitone stepDemand := by
  intro p q hpq
  unfold stepDemand
  split_ifs <;> norm_num <;> linarith

example : argmaxOn (monopolyProfitPC stepDemand) 0 {1, 3} = {1} ∧
    argmaxOn (monopolyProfitPC stepDemand) (9/10) {1, 3} = {3} := by
  constructor <;> ext p <;> simp only [mem_argmaxOn, mem_insert, mem_singleton] <;>
    constructor
  · rintro ⟨hp | hp, h⟩
    · exact hp
    · have := h 1 (by norm_num)
      subst hp
      norm_num [monopolyProfitPC, stepDemand] at this
  · rintro rfl
    refine ⟨by norm_num, fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [monopolyProfitPC, stepDemand]
  · rintro ⟨hp | hp, h⟩
    · have := h 3 (by norm_num)
      subst hp
      norm_num [monopolyProfitPC, stepDemand] at this
    · exact hp
  · rintro rfl
    refine ⟨by norm_num, fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [monopolyProfitPC, stepDemand]

/-- The cap binds in the witness: at cost `9/10` on the grid `{1, 3}`, a cap at `2` forces the
price `1`, while a cap at `3` allows the optimal price `3`. -/
example : argmaxOn (monopolyProfitPC stepDemand) (9/10) (({1, 3} : Finset ℝ).filter (· ≤ 2)) =
      {1} ∧
    argmaxOn (monopolyProfitPC stepDemand) (9/10) (({1, 3} : Finset ℝ).filter (· ≤ 3)) = {3} := by
  have h2 : ({1, 3} : Finset ℝ).filter (· ≤ 2) = {1} := by
    ext x; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · norm_num at h
    · rintro rfl; norm_num
  have h3 : ({1, 3} : Finset ℝ).filter (· ≤ 3) = {1, 3} := by
    ext x; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl) <;> norm_num
  rw [h2, h3]
  constructor
  · ext p; simp only [mem_argmaxOn, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun y hy => by rw [hy]⟩
  · ext p; simp only [mem_argmaxOn, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp | hp, h⟩
      · have := h 3 (by norm_num)
        subst hp
        norm_num [monopolyProfitPC, stepDemand] at this
      · exact hp
    · rintro rfl
      refine ⟨by norm_num, fun y hy => ?_⟩
      rcases hy with rfl | rfl <;> norm_num [monopolyProfitPC, stepDemand]

end Econ
