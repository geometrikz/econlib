/-
# Monotone comparative statics with a rising choice set

Milgrom and Shannon (1994), *Monotone Comparative Statics*, Econometrica, Thm. 4, on a chain;
under increasing differences, Topkis (1978) and Topkis (1998), §2.8.
This file continues `Foundations/MonotoneCS`, where the choice set is held fixed: here both the
parameter `t` and the finite choice set `S` may rise, the latter in the strong set order (for
instance a price grid under a rising price cap, `restrictLE_strongSetLE`).

* `milgrom_shannon_joint`: `f` has single crossing iff `argmax_S f(·, t)` is nondecreasing in
  `(t, S)` in the strong set order.
* `greatest_argmax_mono_joint`, `least_argmax_mono_joint`: hence the greatest and the least
  maximizers rise with `(t, S)`.
* `restrictLE_strongSetLE`: truncating a finite set from above at a rising cap rises in the
  strong set order.
-/
module

public import EconLean.Foundations.MonotoneCS

@[expose] public section

namespace Econ

open Finset

variable {X T : Type*} [LinearOrder X] [Preorder T]

/-- **Milgrom–Shannon theorem with a rising choice set** (1994, Thm. 4, on a chain): `f` has
the single crossing property iff for all finite `S ≤ₛ S'` and `t ≤ t'`,
`argmax_S f(·, t) ≤ₛ argmax_{S'} f(·, t')`. -/
theorem milgrom_shannon_joint (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S S' : Finset X), StrongSetLE S S' → ∀ t t' : T, t ≤ t' →
        StrongSetLE (argmaxOn f t S) (argmaxOn f t' S') := by
  constructor
  · intro hsc S S' hSS' t t' htt' a ha b hb
    obtain ⟨haS, ha⟩ := mem_argmaxOn.1 ha
    obtain ⟨hbS, hb⟩ := mem_argmaxOn.1 hb
    obtain ⟨hminS, hmaxS'⟩ := hSS' a haS b hbS
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact ⟨mem_argmaxOn.2 ⟨haS, ha⟩, mem_argmaxOn.2 ⟨hbS, hb⟩⟩
    · rw [min_eq_right hba] at hminS ⊢
      rw [max_eq_left hba] at hmaxS' ⊢
      -- `b ∈ S`, so `a` beats `b` at `t`, hence at `t'`; and `a ∈ S'`
      have h1 := (hsc b a hba t t' htt').1 (ha b hminS)
      refine ⟨mem_argmaxOn.2 ⟨hminS, fun y hy => ?_⟩,
        mem_argmaxOn.2 ⟨hmaxS', fun y hy => (hb y hy).trans h1⟩⟩
      have h2 : f a t ≤ f b t := by
        by_contra hlt
        push Not at hlt
        have := (hsc b a hba t t' htt').2 hlt
        linarith [hb a hmaxS']
      exact (ha y hy).trans h2
  · intro h
    refine (milgrom_shannon f).2 fun S t t' htt' => h S S (fun a ha b hb => ?_) t t' htt'
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]; exact ⟨ha, hb⟩
    · rw [min_eq_right hba, max_eq_left hba]; exact ⟨hb, ha⟩

/-- The greatest maximizer rises with the parameter and the choice set. -/
theorem greatest_argmax_mono_joint {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Finset X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hSS' : StrongSetLE S S') {t t' : T} (htt' : t ≤ t') :
    (argmaxOn f t S).max' (argmaxOn_nonempty f t hS) ≤
      (argmaxOn f t' S').max' (argmaxOn_nonempty f t' hS') := by
  set a := (argmaxOn f t S).max' (argmaxOn_nonempty f t hS)
  set b := (argmaxOn f t' S').max' (argmaxOn_nonempty f t' hS')
  have h := ((milgrom_shannon_joint f).1 hsc S S' hSS' t t' htt' a (max'_mem _ _) b
    (max'_mem _ _)).2
  exact (le_max_left a b).trans ((argmaxOn f t' S').le_max' _ h)

/-- The least maximizer rises with the parameter and the choice set. -/
theorem least_argmax_mono_joint {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Finset X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hSS' : StrongSetLE S S') {t t' : T} (htt' : t ≤ t') :
    (argmaxOn f t S).min' (argmaxOn_nonempty f t hS) ≤
      (argmaxOn f t' S').min' (argmaxOn_nonempty f t' hS') := by
  set a := (argmaxOn f t S).min' (argmaxOn_nonempty f t hS)
  set b := (argmaxOn f t' S').min' (argmaxOn_nonempty f t' hS')
  have h := ((milgrom_shannon_joint f).1 hsc S S' hSS' t t' htt' a (min'_mem _ _) b
    (min'_mem _ _)).1
  exact ((argmaxOn f t S).min'_le _ h).trans (min_le_right a b)

/-- Truncating a finite set at a rising cap `k ≤ k'` rises in the strong set order. -/
theorem restrictLE_strongSetLE (S : Finset X) {k k' : X} (hk : k ≤ k') :
    StrongSetLE (S.filter (· ≤ k)) (S.filter (· ≤ k')) := by
  intro a ha b hb
  rw [mem_filter] at ha hb
  refine ⟨mem_filter.2 ⟨?_, (min_le_left a b).trans ha.2⟩,
    mem_filter.2 ⟨?_, max_le (ha.2.trans hk) hb.2⟩⟩
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; exact ha.1
    · rw [min_eq_right h]; exact hb.1
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; exact hb.1
    · rw [max_eq_left h]; exact ha.1

end Econ
