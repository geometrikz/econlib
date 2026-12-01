/-
# Bala–Goyal: the wheel in the one-way flow model

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §3 (one-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

**Model.** `m + 2 ≥ 2` agents `Fin (m + 2)`. Agent `i` chooses a set `gᵢ` of
agents to link to and pays `c` per link. Information flows only along links,
towards the sponsor: `i` observes `j` if there is a chain of links
`i → k₁ → ⋯ → j`, each sponsored by its tail (`Observes`, reflexive).
`payoffᵢ(g) =` number of agents `i` observes (itself included) `− c |gᵢ|`.
A **strict Nash network** is one where every change of an agent's own links
strictly lowers its payoff. This is the linear special case of BG's payoff
`Φ(μ, ν)` (increasing in agents observed, decreasing in links formed), as in
Jackson (2008). Unlike BG, an agent may list itself; such a self-link only
costs `c`.

**Results.**
* `observes_wheel`: in the **wheel** (`k` links to `k + 1`, cyclically) every
  agent observes everyone.
* `wheel_strict`: for `0 < c < m + 1` (that is, `0 < c < n − 1`) the wheel
  is a strict Nash network. Dropping one's link loses everyone else (and
  `n − c > 1`); linking elsewhere instead misses agent `i + 1`, whom only `i`
  links to; adding links costs more and cannot raise the payoff above `n`.

Not formalized: BG's characterization that every strict Nash network is a
wheel or empty (so the wheel is the unique one for `c < 1`, while for
`1 < c < n − 1` the empty network is strict Nash too), and the dynamics.
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyalOneWay

open Finset

open scoped Classical

variable {m : ℕ}

/-- A profile: the set of agents each agent links to. -/
abbrev Profile (m : ℕ) := Fin (m + 2) → Finset (Fin (m + 2))

/-- `i` observes `j`: a chain of links from `i` to `j`, each sponsored by its tail. -/
def Observes (g : Profile m) (i j : Fin (m + 2)) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ g a) i j

/-- Number of agents `i` observes, itself included. -/
def reach (g : Profile m) (i : Fin (m + 2)) : ℕ := (univ.filter (Observes g i)).card

/-- Payoff: agents observed minus link costs. -/
def payoff (c : ℝ) (g : Profile m) (i : Fin (m + 2)) : ℝ := reach g i - c * (g i).card

/-- Strict Nash network. -/
def IsStrictNash (c : ℝ) (g : Profile m) : Prop :=
  ∀ i s, s ≠ g i → payoff c (Function.update g i s) i < payoff c g i

/-- The wheel: each agent links to the next one. -/
def wheel : Profile m := fun k => {k + 1}

theorem reach_le (g : Profile m) (i : Fin (m + 2)) : reach g i ≤ m + 2 :=
  (card_filter_le _ _).trans (by simp)

/-- **In the wheel everyone observes everyone.** -/
theorem observes_wheel (i b : Fin (m + 2)) : Observes (wheel (m := m)) i b := by
  suffices h : ∀ k : ℕ, ∀ b : Fin (m + 2), ((b - i : Fin (m + 2)) : ℕ) = k →
      Observes (wheel (m := m)) i b from h _ b rfl
  intro k
  induction k with
  | zero =>
    intro b hb
    have : b - i = 0 := Fin.ext hb
    rw [sub_eq_zero.1 this]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro b hb
    have hne : b - i ≠ 0 := fun h => by rw [h] at hb; simp at hb
    have ha : ((b - 1 - i : Fin (m + 2)) : ℕ) = k := by
      rw [sub_right_comm, Fin.coe_sub_one]; simp [hne, hb]
    refine Relation.ReflTransGen.tail (ih _ ha) ?_
    simp [wheel]

theorem reach_wheel (i : Fin (m + 2)) : reach (wheel (m := m)) i = m + 2 := by
  unfold reach
  rw [filter_true_of_mem fun b _ => observes_wheel i b, card_univ, Fintype.card_fin]

/-- Without own links, `i` observes only itself. -/
theorem reach_update_empty (g : Profile m) (i : Fin (m + 2)) :
    reach (Function.update g i ∅) i ≤ 1 := by
  have h : ∀ b, Observes (Function.update g i ∅) i b → b = i := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail a b _ hab ih =>
      subst ih
      simp at hab
  unfold reach
  refine (card_le_card (t := {i}) fun b hb => ?_).trans (by simp)
  simp only [mem_filter, mem_univ, true_and] at hb
  simp [h b hb]

/-- If `i` does not link to `i + 1` in a deviation from the wheel, `i` does
not observe `i + 1` (only `i` links to `i + 1`). -/
theorem not_observes_next (i : Fin (m + 2)) {s : Finset (Fin (m + 2))} (hs : i + 1 ∉ s) :
    reach (Function.update (wheel (m := m)) i s) i ≤ m + 1 := by
  have h : ∀ b, Observes (Function.update (wheel (m := m)) i s) i b → b ≠ i + 1 := by
    intro b hb
    induction hb with
    | refl => intro h; have := congrArg (· - i) h; simp at this
    | @tail a b _ hab _ =>
      by_cases hai : a = i
      · subst hai
        simp only [Function.update_self] at hab
        exact fun h => hs (h ▸ hab)
      · simp only [Function.update_of_ne hai, wheel, mem_singleton] at hab
        rw [hab]
        intro h
        exact hai (add_right_cancel h)
  unfold reach
  refine (card_le_card (t := univ.erase (i + 1)) fun b hb => ?_).trans (by simp)
  simp only [mem_filter, mem_univ, true_and] at hb
  exact mem_erase.2 ⟨h b hb, mem_univ _⟩

/-- **The wheel is a strict Nash network** for `0 < c < n − 1` (`n = m + 2`). -/
theorem wheel_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) :
    IsStrictNash c (wheel (m := m)) := by
  intro i s hs
  unfold payoff
  rw [reach_wheel]
  have hw : ((wheel (m := m) i).card : ℝ) = 1 := by simp [wheel]
  rw [hw]
  simp only [Function.update_self]
  have hR : ((reach (Function.update (wheel (m := m)) i s) i : ℕ) : ℝ) ≤ m + 2 := by
    exact_mod_cast reach_le _ i
  by_cases he : s = ∅
  · subst he
    have h1 : ((reach (Function.update (wheel (m := m)) i ∅) i : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast reach_update_empty _ i
    simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero]
    push_cast
    linarith
  · have hne : s.Nonempty := nonempty_iff_ne_empty.2 he
    by_cases hn : i + 1 ∈ s
    · -- `s` strictly contains `{i + 1}`
      have hsub : ({i + 1} : Finset (Fin (m + 2))) ⊂ s :=
        ssubset_of_subset_of_ne (singleton_subset_iff.2 hn) (fun h => hs (by simp [wheel, h]))
      have h2 : (2 : ℝ) ≤ s.card := by
        have := card_lt_card hsub
        rw [card_singleton] at this
        exact_mod_cast this
      push_cast
      nlinarith
    · have h1 : ((reach (Function.update (wheel (m := m)) i s) i : ℕ) : ℝ) ≤ m + 1 := by
        exact_mod_cast not_observes_next i hn
      have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 hne
      push_cast
      nlinarith

end BalaGoyalOneWay

end Econ
