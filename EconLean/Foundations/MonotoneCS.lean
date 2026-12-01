/-
# Monotone comparative statics: the Milgrom–Shannon theorem

Milgrom and Shannon (1994), *Monotone Comparative Statics*, Econometrica, Thm. 4; Topkis (1978).
A choice `x` from a linearly ordered set (a chain: prices, quantities, effort levels) is made to
maximize `f x t`, where `t` is a parameter in a preordered set.

* `SingleCrossing f`: `f` has the **single crossing property** in `(x; t)`: for `x ≤ x'` and
  `t ≤ t'`, if `x'` is weakly (strictly) better than `x` at `t`, it is weakly (strictly) better
  at `t'`.
* `StrongSetLE A B`: `A` is below `B` in the **strong set order** (Veinott): for `a ∈ A`,
  `b ∈ B`, `min a b ∈ A` and `max a b ∈ B`.
* `milgrom_shannon` (the **Milgrom–Shannon theorem** on a chain, fixed-choice-set case): `f` has
  single crossing iff for every fixed finite choice set `S` the set of maximizers
  `argmax_S f(·, t)` is nondecreasing in `t` in the strong set order. (Milgrom–Shannon's Thm. 4
  is monotonicity in `(t, S)` jointly; the rising-`S` case is in
  `Foundations/MonotoneCSJoint`.)
* `greatest_argmax_mono`, `least_argmax_mono`: hence the greatest and the least maximizers are
  nondecreasing in `t`.
* `singleCrossing_of_increasingDiff`: increasing differences imply single crossing (observed in
  Milgrom–Shannon 1994; cf. Topkis 1978). A witness shows the converse fails.

The parameter set `T` is only preordered, which is more general than the papers.

On a chain every function is quasisupermodular in `x` (Milgrom–Shannon 1994), so the chain
theorem is the special case of `milgrom_shannon_lattice` (`Foundations/MonotoneCSLattice.lean`)
via `quasiSupermodular_of_linearOrder`, `latticeStrongSetLE_iff` and `singleCrossingOn_iff`.
Infinite choice sets (where maximizers need not exist) are in
`Foundations/MonotoneCSInfinite`.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Econ

open Finset

variable {X T : Type*} [LinearOrder X] [Preorder T]

/-- **Single crossing** of `f` in `(x; t)` (Milgrom–Shannon 1994). -/
def SingleCrossing (f : X → T → ℝ) : Prop :=
  ∀ x x', x ≤ x' → ∀ t t', t ≤ t' →
    (f x t ≤ f x' t → f x t' ≤ f x' t') ∧ (f x t < f x' t → f x t' < f x' t')

/-- **Increasing differences** of `f` in `(x, t)`. -/
def IncreasingDiff (f : X → T → ℝ) : Prop :=
  ∀ x x', x ≤ x' → ∀ t t', t ≤ t' → f x' t - f x t ≤ f x' t' - f x t'

/-- The maximizers of `f(·, t)` on the finite set `S`. -/
noncomputable def argmaxOn (f : X → T → ℝ) (t : T) (S : Finset X) : Finset X :=
  S.filter fun x => ∀ y ∈ S, f y t ≤ f x t

/-- The **strong set order** (Veinott): `A ≤ₛ B`. -/
def StrongSetLE (A B : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, min a b ∈ A ∧ max a b ∈ B

omit [LinearOrder X] [Preorder T] in
lemma mem_argmaxOn {f : X → T → ℝ} {t : T} {S : Finset X} {x : X} :
    x ∈ argmaxOn f t S ↔ x ∈ S ∧ ∀ y ∈ S, f y t ≤ f x t := mem_filter

omit [LinearOrder X] [Preorder T] in
lemma argmaxOn_nonempty (f : X → T → ℝ) (t : T) {S : Finset X} (hS : S.Nonempty) :
    (argmaxOn f t S).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (fun x => f x t) hS
  exact ⟨x, mem_argmaxOn.2 ⟨hx, hmax⟩⟩

/-- Increasing differences imply single crossing (Milgrom–Shannon 1994; cf. Topkis 1978). -/
theorem singleCrossing_of_increasingDiff {f : X → T → ℝ} (h : IncreasingDiff f) :
    SingleCrossing f := fun x x' hx t t' ht => by
  have := h x x' hx t t' ht
  exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩

/-- **Milgrom–Shannon theorem** (1994, Thm. 4, on a chain, specialized to a fixed finite
choice set): `f` has the single crossing property iff for every finite choice set the maximizers
are nondecreasing in the parameter in the strong set order. -/
theorem milgrom_shannon (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S : Finset X) (t t' : T), t ≤ t' → StrongSetLE (argmaxOn f t S) (argmaxOn f t' S) := by
  constructor
  · intro hsc S t t' htt' a ha b hb
    obtain ⟨haS, ha⟩ := mem_argmaxOn.1 ha
    obtain ⟨hbS, hb⟩ := mem_argmaxOn.1 hb
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact ⟨mem_argmaxOn.2 ⟨haS, ha⟩, mem_argmaxOn.2 ⟨hbS, hb⟩⟩
    · rw [min_eq_right hba, max_eq_left hba]
      -- `a` beats `b` at `t`, hence at `t'`
      have h1 := (hsc b a hba t t' htt').1 (ha b hbS)
      refine ⟨mem_argmaxOn.2 ⟨hbS, fun y hy => ?_⟩,
        mem_argmaxOn.2 ⟨haS, fun y hy => (hb y hy).trans h1⟩⟩
      -- `b` is at least as good as `a` at `t`, else `a` would be strictly better at `t'`
      have h2 : f a t ≤ f b t := by
        by_contra hlt
        push Not at hlt
        have := (hsc b a hba t t' htt').2 hlt
        linarith [hb a haS]
      exact (ha y hy).trans h2
  · intro hmono x x' hxx' t t' htt'
    set S : Finset X := {x, x'}
    have hxS : x ∈ S := by simp [S]
    have hx'S : x' ∈ S := by simp [S]
    have hall : ∀ y ∈ S, y = x ∨ y = x' := by simp [S]
    obtain ⟨b, hb⟩ := argmaxOn_nonempty f t' ⟨x, hxS⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · -- `x'` is a maximizer at `t`, so `max x' b = x'` is one at `t'`
      have hx'A : x' ∈ argmaxOn f t S := mem_argmaxOn.2 ⟨hx'S, fun y hy => by
        rcases hall y hy with rfl | rfl
        · exact h
        · exact le_rfl⟩
      have hmax := (hmono S t t' htt' x' hx'A b hb).2
      have hbS := (mem_argmaxOn.1 hb).1
      have : max x' b = x' := by
        rcases hall b hbS with rfl | rfl
        · exact max_eq_left hxx'
        · exact max_self _
      rw [this] at hmax
      exact (mem_argmaxOn.1 hmax).2 x hxS
    · -- `x'` is the only maximizer at `t`; if `x` were a maximizer at `t'`, so would be at `t`
      by_contra hle
      push Not at hle
      have hxB : x ∈ argmaxOn f t' S := mem_argmaxOn.2 ⟨hxS, fun y hy => by
        rcases hall y hy with rfl | rfl
        · exact le_rfl
        · exact hle⟩
      have hx'A : x' ∈ argmaxOn f t S := mem_argmaxOn.2 ⟨hx'S, fun y hy => by
        rcases hall y hy with rfl | rfl
        · exact h.le
        · exact le_rfl⟩
      have hmin := (hmono S t t' htt' x' hx'A x hxB).1
      rw [min_eq_right hxx'] at hmin
      have := (mem_argmaxOn.1 hmin).2 x' hx'S
      linarith

/-- **The greatest maximizer is nondecreasing** in the parameter under single crossing. -/
theorem greatest_argmax_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S : Finset X}
    (hS : S.Nonempty) {t t' : T} (htt' : t ≤ t') :
    (argmaxOn f t S).max' (argmaxOn_nonempty f t hS) ≤
      (argmaxOn f t' S).max' (argmaxOn_nonempty f t' hS) := by
  set a := (argmaxOn f t S).max' (argmaxOn_nonempty f t hS)
  set b := (argmaxOn f t' S).max' (argmaxOn_nonempty f t' hS)
  have h := ((milgrom_shannon f).1 hsc S t t' htt' a (max'_mem _ _) b (max'_mem _ _)).2
  exact (le_max_left a b).trans ((argmaxOn f t' S).le_max' _ h)

/-- **The least maximizer is nondecreasing** in the parameter under single crossing. -/
theorem least_argmax_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S : Finset X}
    (hS : S.Nonempty) {t t' : T} (htt' : t ≤ t') :
    (argmaxOn f t S).min' (argmaxOn_nonempty f t hS) ≤
      (argmaxOn f t' S).min' (argmaxOn_nonempty f t' hS) := by
  set a := (argmaxOn f t S).min' (argmaxOn_nonempty f t hS)
  set b := (argmaxOn f t' S).min' (argmaxOn_nonempty f t' hS)
  have h := ((milgrom_shannon f).1 hsc S t t' htt' a (min'_mem _ _) b (min'_mem _ _)).1
  exact ((argmaxOn f t S).min'_le _ h).trans (min_le_right a b)

/-! ### Witnesses -/

/-- `f x t = x * t` has increasing differences on `ℝ × ℝ`, hence single crossing. -/
example : SingleCrossing (fun x t : ℝ => x * t) :=
  singleCrossing_of_increasingDiff fun x x' hx t t' ht => by nlinarith

/-- Single crossing does not imply increasing differences (with
`singleCrossing_of_increasingDiff`, it is strictly weaker): `f x t = 2x` at `t = false` and
`f x t = x` at `t = true` preserves the sign of every difference but shrinks it. -/
example : SingleCrossing (fun (x : ℝ) (t : Bool) => if t then x else 2 * x) ∧
    ¬ IncreasingDiff (fun (x : ℝ) (t : Bool) => if t then x else 2 * x) := by
  refine ⟨fun x x' hx t t' ht => ?_, fun h => ?_⟩
  · cases t <;> cases t' <;> simp at ht ⊢
  · have := h 0 1 (by norm_num) false true (by decide)
    norm_num at this

end Econ
