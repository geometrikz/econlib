/-
# Bala–Goyal one-way flow: Nash networks for cheap links, the empty network

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §3 (one-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

Same (linear) one-way flow model as `BalaGoyalOneWay.lean`, with `m + 2 ≥ 2`
agents.

**Results.**
* `observes_all_of_nash`: if `c < 1`, in every Nash network every agent
  observes every other agent (otherwise it could link to an unobserved agent
  and gain at least `1 − c > 0`).
* `nash_sponsors_link`: hence, if `c < 1`, in every Nash network every agent
  sponsors at least one link (possibly, as stated, a self-link; agents may
  list themselves in this model, unlike BG).
* `wheel_nash`: the hypotheses are satisfiable: the wheel is Nash for
  `0 < c < n − 1`.
* `empty_strict_iff`: the empty network is a strict Nash network iff `c > 1`
  (at `c ≤ 1` linking to one agent yields `2 − c ≥ 1`).

Not formalized: BG's characterization that every strict Nash network is a
wheel or empty, and the minimality of Nash networks.
-/
module

public import EconLean.Networks.BalaGoyalOneWay

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyalOneWay

open Finset

open scoped Classical

variable {m : ℕ}

/-- Nash network (one-way flow). -/
def IsNash (c : ℝ) (g : Profile m) : Prop :=
  ∀ i s, payoff c (Function.update g i s) i ≤ payoff c g i

theorem IsStrictNash.isNash {c : ℝ} {g : Profile m} (h : IsStrictNash c g) : IsNash c g := by
  intro i s
  by_cases hs : s = g i
  · subst hs; simp
  · exact (h i s hs).le

/-- Non-vacuity: the wheel is a Nash network for `0 < c < n − 1`. -/
theorem wheel_nash {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) : IsNash c (wheel (m := m)) :=
  (wheel_strict hc0 hc1).isNash

theorem observes_mono {g g' : Profile m} (h : ∀ a, g a ⊆ g' a) {i j : Fin (m + 2)}
    (hij : Observes g i j) : Observes g' i j := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (h _ hab)

/-- **Cheap links: everyone observes everyone** in a Nash network (`c < 1`). -/
theorem observes_all_of_nash {c : ℝ} (hc : c < 1) {g : Profile m} (h : IsNash c g)
    (i j : Fin (m + 2)) : Observes g i j := by
  by_contra hij
  set g' := Function.update g i (insert j (g i))
  have hsub : ∀ a, g a ⊆ g' a := fun a => by
    by_cases ha : a = i
    · subst ha; simp [g', subset_insert]
    · simp [g', Function.update_of_ne ha]
  have hj' : Observes g' i j := Relation.ReflTransGen.single (by simp [g'])
  have hreach : reach g i + 1 ≤ reach g' i := by
    unfold reach
    have : insert j (univ.filter (Observes g i)) ⊆ univ.filter (Observes g' i) := by
      intro k hk
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hk
      · exact hj'
      · exact observes_mono hsub hk
    have := card_le_card this
    rwa [card_insert_of_notMem (by simpa using hij)] at this
  have hcost : (g' i).card ≤ (g i).card + 1 := by
    simp only [g', Function.update_self]; exact card_insert_le _ _
  have hN := h i (insert j (g i))
  unfold payoff at hN
  have h1 : ((reach g i : ℕ) : ℝ) + 1 ≤ reach g' i := by exact_mod_cast hreach
  have h2 : ((g' i).card : ℝ) ≤ (g i).card + 1 := by exact_mod_cast hcost
  rcases le_or_gt 0 c with hc0 | hc0
  · have := mul_le_mul_of_nonneg_left h2 hc0
    simp only [g'] at h1 this
    linarith
  · have hsub' : ((g i).card : ℝ) ≤ (g' i).card := by exact_mod_cast card_le_card (hsub i)
    have := mul_le_mul_of_nonpos_left hsub' hc0.le
    simp only [g'] at h1 this
    linarith

/-- **Cheap links: everyone sponsors a link** in a Nash network (`c < 1`). -/
theorem nash_sponsors_link {c : ℝ} (hc : c < 1) {g : Profile m} (h : IsNash c g)
    (i : Fin (m + 2)) : (g i).Nonempty := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := ⟨i + 1, fun e => by have := congrArg (· - i) e; simp at this⟩
  rcases Relation.ReflTransGen.cases_head (observes_all_of_nash hc h i j) with e | ⟨k, hk, -⟩
  · exact absurd e.symm hj
  · exact ⟨k, hk⟩

/-- In the empty network an agent observes only itself. -/
theorem reach_empty (i : Fin (m + 2)) :
    reach (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i = 1 := by
  have hle := reach_update_empty (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i
  rw [Function.update_eq_self_iff.2 rfl] at hle
  have hpos : 0 < reach (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i :=
    card_pos.2 ⟨i, by simp [Observes, Relation.ReflTransGen.refl]⟩
  omega

/-- After a deviation from the empty network, `i` observes only itself and its targets. -/
theorem reach_from_empty (i : Fin (m + 2)) (s : Finset (Fin (m + 2))) :
    reach (Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i s) i ≤
      (s.erase i).card + 1 := by
  set g := Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i s
  have hcl : ∀ b, Observes g i b → b = i ∨ b ∈ s := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases ih with rfl | ha
      · simp only [g, Function.update_self] at hab; exact Or.inr hab
      · by_cases hai : a = i
        · subst hai; simp only [g, Function.update_self] at hab; exact Or.inr hab
        · simp [g, Function.update_of_ne hai] at hab
  unfold reach
  refine (card_le_card fun b hb => ?_).trans (card_insert_le i (s.erase i))
  simp only [mem_filter, mem_univ, true_and] at hb
  rcases hcl b hb with rfl | hb'
  · exact mem_insert_self _ _
  · by_cases hbi : b = i
    · rw [hbi]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.2 ⟨hbi, hb'⟩)

/-- **The empty network is strict Nash iff `c > 1`** (one-way flow). -/
theorem empty_strict_iff {c : ℝ} :
    IsStrictNash c (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) ↔ 1 < c := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h01 : (1 : Fin (m + 2)) ≠ 0 := by simp
    have hlt := h 0 {1} (by simp)
    unfold payoff at hlt
    rw [reach_empty] at hlt
    have hobs : Observes (Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) 0
        {1}) 0 1 := Relation.ReflTransGen.single (by simp)
    have h2 : 2 ≤ reach (Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) 0
        {1}) 0 := by
      unfold reach
      have : ({0, 1} : Finset (Fin (m + 2))) ⊆ univ.filter (Observes (Function.update
          (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) 0 {1}) 0) := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · simp [Observes, Relation.ReflTransGen.refl]
        · simpa using hobs
      have := card_le_card this
      rwa [card_pair h01.symm] at this
    have h2' : (2 : ℝ) ≤ (reach (Function.update (fun _ : Fin (m + 2) =>
        (∅ : Finset (Fin (m + 2)))) 0 {1}) 0 : ℕ) := by exact_mod_cast h2
    simp only [Function.update_self, card_singleton, Nat.cast_one, mul_one, card_empty,
      Nat.cast_zero, mul_zero, sub_zero] at hlt
    linarith
  · intro hc i s hs
    have hne : s.Nonempty := nonempty_iff_ne_empty.2 hs
    have h1 := reach_from_empty i s
    unfold payoff
    rw [reach_empty]
    simp only [Function.update_self, card_empty, Nat.cast_zero, mul_zero, sub_zero,
      Nat.cast_one]
    have h1' : ((reach (Function.update (fun _ : Fin (m + 2) => (∅ : Finset (Fin (m + 2)))) i s)
        i : ℕ) : ℝ) ≤ (s.erase i).card + 1 := by exact_mod_cast h1
    have h3 : ((s.erase i).card : ℝ) ≤ s.card := by
      exact_mod_cast card_le_card (erase_subset _ _)
    have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 hne
    nlinarith

end BalaGoyalOneWay

end Econ
