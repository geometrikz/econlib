/-
# Bala–Goyal: strict Nash networks and the periphery-sponsored star

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §4 (two-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

Same model as `BalaGoyal.lean`. A profile is a **strict Nash network** if
every agent is strictly worse off after any change of its own links
(`IsStrictNash`).

**Results.**
* `centerStar_strict`: for `0 < c < 1` the center-sponsored star is a strict
  Nash network (existence only; BG also show it is the unique one). (At `c = 0` adding links is free, at `c = 1` the center is
  indifferent about a link.)
* `empty_strict`: for `c > 1` the empty network is a strict Nash network
  (existence only; BG also show it is the unique one).
* `periStar_nash`: for `0 ≤ c ≤ n − 1` the periphery-sponsored star (every
  other agent links to the center, which sponsors nothing) is a Nash network,
  so connected Nash networks exist even when links cost more than the value
  of one contact (`1 < c ≤ n − 1`). (That the center-sponsored star is not
  Nash for `c > 1` is not stated here.) For `n ≥ 3` the periphery-sponsored
  star is never strict: a leaf can move its link from the center to another
  leaf without changing its payoff.

Not formalized: uniqueness in BG's characterization of strict Nash networks,
and the one-way flow model.
-/
module

public import EconLean.Networks.BalaGoyal

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyal

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ}

/-- Strict Nash network: every change of an agent's own links strictly lowers
its payoff. -/
def IsStrictNash (c : ℝ) (g : Profile n) : Prop :=
  ∀ i s, s ≠ g i → payoff c (Function.update g i s) i < payoff c g i

theorem IsStrictNash.isNash {c : ℝ} {g : Profile n} (h : IsStrictNash c g) : IsNash c g := by
  intro i s
  by_cases hs : s = g i
  · subst hs; simp
  · exact (h i s hs).le

/-- **The center-sponsored star is strict Nash** for `0 < c < 1`. -/
theorem centerStar_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (o : Fin n) :
    IsStrictNash c (centerStar o) := by
  intro i s hs
  unfold payoff
  rw [reach_centerStar]
  have hn : 1 ≤ n := i.pos
  by_cases hi : i = o
  · subst hi
    have hsolo : ∀ k, k ≠ i → Function.update (centerStar i) i s k = ∅ := fun k hk => by
      simp [centerStar, hk]
    have h1 := reach_le_solo hsolo
    simp only [Function.update_self] at h1 ⊢
    have h1' : ((reach (Function.update (centerStar i) i s) i : ℕ) : ℝ) ≤
        (s.erase i).card + 1 := by exact_mod_cast h1
    have hc : ((centerStar i i).card : ℝ) = n - 1 := by
      simp only [centerStar, ite_true]
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hn,
        Nat.cast_one]
    rw [hc]
    have hsub : s.erase i ⊆ univ.erase i := erase_subset_erase i (subset_univ s)
    have hcardU : (univ.erase i).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    by_cases heq : s.erase i = univ.erase i
    · -- then `i ∈ s`: `s = univ`, one wasted self-link
      have his : i ∈ s := by
        by_contra his
        apply hs
        simp only [centerStar, ite_true]
        rw [← heq, erase_eq_of_notMem his]
      have hcs : s.card = (s.erase i).card + 1 := (card_erase_add_one his).symm
      rw [heq, hcardU] at hcs
      have hcs' : (s.card : ℝ) = n := by
        rw [hcs]; push_cast [Nat.cast_sub hn]; ring
      rw [heq, hcardU] at h1'
      push_cast [Nat.cast_sub hn] at h1'
      rw [hcs']
      nlinarith
    · have hlt : (s.erase i).card < n - 1 :=
        hcardU ▸ card_lt_card (ssubset_of_subset_of_ne hsub heq)
      have hlt' : ((s.erase i).card : ℝ) ≤ n - 2 := by
        have : (s.erase i).card + 1 ≤ n - 1 := hlt
        have : (((s.erase i).card + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast [Nat.cast_sub hn] at this
        linarith
      have h3' : ((s.erase i).card : ℝ) ≤ s.card := by
        exact_mod_cast card_le_card (erase_subset _ _)
      nlinarith
  · have hc : (centerStar o i).card = 0 := by simp [centerStar, hi]
    have hs' : s.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h; apply hs; rw [h]; simp [centerStar, hi]
    have h1 : ((reach (Function.update (centerStar o) i s) i : ℕ) : ℝ) ≤ n := by
      exact_mod_cast reach_le _ i
    have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 hs'
    rw [hc]
    simp only [Function.update_self, Nat.cast_zero, mul_zero, sub_zero]
    nlinarith

/-- **The empty network is strict Nash** for `c > 1`. -/
theorem empty_strict {c : ℝ} (hc : 1 < c) : IsStrictNash c (fun _ : Fin n => ∅) := by
  intro i s hs
  have hsolo : ∀ k, k ≠ i → Function.update (fun _ : Fin n => (∅ : Finset (Fin n))) i s k = ∅ :=
    fun k hk => by simp [Function.update_of_ne hk]
  have h1 := reach_le_solo hsolo
  simp only [Function.update_self] at h1
  have h0 : reach (fun _ : Fin n => (∅ : Finset (Fin n))) i = 1 := by
    have := reach_le_solo (g := fun _ : Fin n => (∅ : Finset (Fin n))) (i := i)
      (fun _ _ => rfl)
    have hpos : 0 < reach (fun _ : Fin n => (∅ : Finset (Fin n))) i :=
      card_pos.2 ⟨i, by simp⟩
    simp at this
    omega
  have hs' : s.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; exact hs h
  unfold payoff
  rw [h0]
  simp only [Function.update_self, card_empty, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one]
  have h1' : ((reach (Function.update (fun _ : Fin n => (∅ : Finset (Fin n))) i s) i : ℕ) : ℝ)
      ≤ (s.erase i).card + 1 := by exact_mod_cast h1
  have h3' : ((s.erase i).card : ℝ) ≤ s.card := by exact_mod_cast card_le_card (erase_subset _ _)
  have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 hs'
  nlinarith

/-- The periphery-sponsored star: every agent other than `o` links to `o`. -/
def periStar (o : Fin n) : Profile n := fun k => if k = o then ∅ else {o}

theorem reach_periStar (o i : Fin n) : reach (periStar o) i = n := by
  have hro : ∀ k, (net (periStar o)).Reachable o k := fun k => by
    by_cases hk : k = o
    · rw [hk]
    · exact (net_adj.2 ⟨Ne.symm hk, Or.inr (by simp [periStar, hk])⟩).reachable
  unfold reach
  rw [filter_true_of_mem fun k _ => (hro i).symm.trans (hro k), card_univ, Fintype.card_fin]

/-- A leaf that links to nobody else is isolated. -/
theorem reach_periStar_isolated {o k : Fin n} (hk : k ≠ o) {s : Finset (Fin n)}
    (hs : ∀ j ∈ s, j = k) : reach (Function.update (periStar o) k s) k ≤ 1 := by
  set g := Function.update (periStar o) k s
  have hcl : ∀ b, (net g).Reachable k b → b = k := by
    intro b hb
    rw [reachable_iff_reflTransGen] at hb
    induction hb with
    | refl => rfl
    | @tail a b _ hab ih =>
      subst ih
      rw [net_adj] at hab
      rcases hab.2 with hb | ha
      · simp only [g, Function.update_self] at hb
        exact absurd (hs b hb).symm hab.1
      · have hbk : b ≠ a := hab.1.symm
        simp only [g, Function.update_of_ne hbk, periStar] at ha
        split_ifs at ha with hbo
        · simp at ha
        · simp at ha; exact absurd ha hk
  unfold reach
  refine (card_le_card (t := {k}) fun b hb => ?_).trans (by simp)
  simp only [mem_filter, mem_univ, true_and] at hb
  simp [hcl b hb]

/-- **The periphery-sponsored star is Nash** for `0 ≤ c ≤ n − 1`. -/
theorem periStar_nash {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ (n : ℝ) - 1) (o : Fin n) :
    IsNash c (periStar o) := by
  intro i s
  unfold payoff
  rw [reach_periStar]
  have hR : ((reach (Function.update (periStar o) i s) i : ℕ) : ℝ) ≤ n := by
    exact_mod_cast reach_le _ i
  by_cases hi : i = o
  · subst hi
    simp only [periStar, ite_true, card_empty, Nat.cast_zero, mul_zero, sub_zero,
      Function.update_self]
    have : 0 ≤ c * (s.card : ℝ) := by positivity
    linarith
  · have hc : ((periStar o i).card : ℝ) = 1 := by simp [periStar, hi]
    rw [hc]
    simp only [Function.update_self]
    by_cases hother : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, -⟩ := hother
      have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 ⟨j, hj⟩
      nlinarith
    · push Not at hother
      have h1 : ((reach (Function.update (periStar o) i s) i : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast reach_periStar_isolated hi hother
      have : 0 ≤ c * (s.card : ℝ) := by positivity
      linarith

end BalaGoyal

end Econ
