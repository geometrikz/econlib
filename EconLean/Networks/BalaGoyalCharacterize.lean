/-
# Bala–Goyal: strict Nash networks in the two-way flow model are stars or empty

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §4 (two-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

Same (linear) model as `BalaGoyal.lean`. BG's characterization: a strict
Nash network is either the center-sponsored star (for `0 < c < 1`) or the
empty network (for `c > 1`).

**Method.**
* `reach_switch`: if `i` sponsors a link to `j` and `j` has another
  neighbour `l ≠ i`, moving the link from `j` to `l` loses nobody `i` reached
  (every agent `i` reached is reached through `i` or through `j`, and `j` is
  now reached through `l`), at no extra cost; so in a strict Nash network
  (`c ≥ 0`) the target of every link is a leaf (`strict_target_leaf`).
* `no_self_link`: for `c > 0` a Nash network has no self-links.
* `sponsor_not_target`: an agent that sponsors a link is not the target of
  any link (it would be a leaf with two links, i.e. a link paid twice).
* For `0 < c < 1` the network is connected, so the agent sponsoring some
  link sponsors links to everyone and nobody else sponsors anything.
* For `c > 1` a sponsor gains by dropping a link to a leaf: it loses one
  contact and saves `c > 1`.

**Results.**
* `strict_iff_centerStar`: for `0 < c < 1` and `n ≥ 2`, a profile is a strict
  Nash network iff it is a center-sponsored star.
* `strict_iff_empty`: for `c > 1`, a profile is a strict Nash network iff it
  is the empty network.

(At `c = 1`, and for `c ≤ 0`, nothing is claimed; at `c = 1` with `n ≥ 2` no
strict Nash network exists. The bound `n ≥ 2` could be weakened to `n ≥ 1`.)
-/
module

public import EconLean.Networks.BalaGoyalStrict

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyal

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ}

/-- **Moving a link to a neighbour of its target** keeps everyone `i` reached. -/
theorem reach_switch {g : Profile n} {i j l : Fin n} (hij : i ≠ j) (hj : j ∈ g i)
    (hli : l ≠ i) (hjl : (net g).Adj j l) :
    reach g i ≤ reach (Function.update g i (insert l ((g i).erase j))) i := by
  set g' := Function.update g i (insert l ((g i).erase j))
  have hsub : ∀ a b, (net g).Adj a b → s(a, b) ≠ s(i, j) → (net g').Adj a b := by
    intro a b hab hs
    rw [net_adj] at hab ⊢
    refine ⟨hab.1, ?_⟩
    rcases hab.2 with hb | ha
    · left
      by_cases hai : a = i
      · subst hai
        have hbj : b ≠ j := fun e => hs (by rw [e])
        simp [g', hbj, hb]
      · simpa [g', Function.update_of_ne hai] using hb
    · right
      by_cases hbi : b = i
      · subst hbi
        have haj : a ≠ j := fun e => hs (by rw [e, Sym2.eq_swap])
        simp [g', haj, ha]
      · simpa [g', Function.update_of_ne hbi] using ha
  have hil : (net g').Adj i l := net_adj.2 ⟨hli.symm, Or.inl (by simp [g'])⟩
  have hjl' : (net g').Adj j l := by
    refine hsub j l hjl fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hij h1.symm
    · exact hli h2
  have hij' : (net g').Reachable i j := hil.reachable.trans hjl'.symm.reachable
  have key : ∀ k, (net g).Reachable i k → (net g').Reachable i k := by
    intro k hk
    rw [reachable_iff_reflTransGen] at hk
    induction hk with
    | refl => rfl
    | @tail a b _ hab ih =>
      by_cases hs : s(a, b) = s(i, j)
      · rcases Sym2.eq_iff.1 hs with ⟨-, hb⟩ | ⟨-, hb⟩
        · rw [hb]; exact hij'
        · rw [hb]
      · exact ih.trans (hsub a b hab hs).reachable
  unfold reach
  exact card_le_card fun k hk => by
    simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact key k hk

/-- **In a strict Nash network the target of every link is a leaf** (`c ≥ 0`). -/
theorem strict_target_leaf {c : ℝ} (hc : 0 ≤ c) {g : Profile n} (h : IsStrictNash c g)
    {i j : Fin n} (hij : i ≠ j) (hj : j ∈ g i) (l : Fin n) (hjl : (net g).Adj j l) : l = i := by
  by_contra hli
  have hlj : l ≠ j := hjl.ne.symm
  set s := insert l ((g i).erase j)
  have hs : s ≠ g i := fun e => by
    have : j ∈ s := e ▸ hj
    simp [s, hlj.symm] at this
  have hlt := h i s hs
  have hreach := reach_switch hij hj hli hjl
  have hcard : s.card ≤ (g i).card := by
    refine (card_insert_le _ _).trans ?_
    rw [card_erase_of_mem hj]
    have := card_pos.2 ⟨j, hj⟩
    omega
  unfold payoff at hlt
  simp only [Function.update_self] at hlt
  have h1 : ((reach g i : ℕ) : ℝ) ≤ reach (Function.update g i s) i := by exact_mod_cast hreach
  have h2 : (s.card : ℝ) ≤ (g i).card := by exact_mod_cast hcard
  have := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- **No self-links** in a Nash network (`c > 0`). -/
theorem no_self_link {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) (i : Fin n) :
    i ∉ g i := by
  intro hi
  set g' := Function.update g i ((g i).erase i)
  have hnet : net g' = net g := by
    ext a b
    rw [net_adj, net_adj]
    refine and_congr_right fun hab => ?_
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ a := Ne.symm hab
      simp [g', hb]
    · by_cases hb : b = i
      · subst hb
        simp [g', ha]
      · simp [g', Function.update_of_ne ha, Function.update_of_ne hb]
  have hN := h i ((g i).erase i)
  unfold payoff at hN
  have hr : reach g' i = reach g i := by unfold reach; rw [hnet]
  simp only [g'] at hr
  rw [hr, Function.update_self, card_erase_of_mem hi] at hN
  have := card_pos.2 ⟨i, hi⟩
  have hc' : (((g i).card - 1 : ℕ) : ℝ) = (g i).card - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hc'] at hN
  linarith

/-- **A sponsor is not a target** in a strict Nash network (`c > 0`). -/
theorem sponsor_not_target {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsStrictNash c g)
    {i j k : Fin n} (hj : j ∈ g i) (hi : i ∈ g k) : False := by
  have hN := h.isNash
  have hij : i ≠ j := fun e => no_self_link hc hN i (e ▸ hj)
  have hki : k ≠ i := fun e => no_self_link hc hN i (e ▸ hi)
  -- `i` is a leaf whose only neighbour is `k`
  have hjk : j = k := strict_target_leaf hc.le h hki hi j (net_adj.2 ⟨hij, Or.inl hj⟩)
  subst hjk
  exact no_double_link hc hN hij hj hi

/-- **Strict Nash networks for `0 < c < 1`** (BG): with at least two agents, a
profile is a strict Nash network iff it is a center-sponsored star. -/
theorem strict_iff_centerStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hn : 2 ≤ n)
    (g : Profile n) : IsStrictNash c g ↔ ∃ o, g = centerStar o := by
  constructor
  · intro h
    have hN := h.isNash
    have hconn := connected_of_nash hc1 hN
    obtain ⟨o, j₀, hj₀⟩ : ∃ o j, j ∈ g o := by
      by_contra hall
      push Not at hall
      have hbot : net g = ⊥ := by
        ext a b
        simp only [net_adj, bot_adj, iff_false, not_and, not_or]
        exact fun _ => ⟨hall a b, hall b a⟩
      have := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hbot, reachable_bot] at this
      simp at this
    have hcl : ∀ k, (net g).Reachable o k → k = o ∨ k ∈ g o := by
      intro k hk
      rw [reachable_iff_reflTransGen] at hk
      induction hk with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ih =>
        rcases ih with rfl | ha
        · rcases (net_adj.1 hab).2 with hb | ho
          · exact Or.inr hb
          · exact (sponsor_not_target hc0 h hj₀ ho).elim
        · have hao : a ≠ o := fun e => no_self_link hc0 hN o (e ▸ ha)
          exact Or.inl (strict_target_leaf hc0.le h hao.symm ha b hab)
    have hall : ∀ k, k ≠ o → k ∈ g o := fun k hk =>
      (hcl k (hconn o k)).resolve_left hk
    refine ⟨o, funext fun k => ?_⟩
    by_cases hk : k = o
    · subst hk
      ext x
      simp only [centerStar, ite_true, mem_erase, mem_univ, and_true]
      constructor
      · intro hx e; exact no_self_link hc0 hN k (e ▸ hx)
      · exact hall x
    · simp only [centerStar, hk, ite_false]
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      exact sponsor_not_target hc0 h hx (hall k hk)
  · rintro ⟨o, rfl⟩
    exact centerStar_strict hc0 hc1 o

/-- **Strict Nash networks for `c > 1`** (BG): a profile is a strict Nash
network iff it is the empty network. -/
theorem strict_iff_empty {c : ℝ} (hc : 1 < c) (g : Profile n) :
    IsStrictNash c g ↔ g = fun _ => ∅ := by
  constructor
  · intro h
    have hc0 : 0 < c := by linarith
    have hN := h.isNash
    funext o
    ext j
    simp only [notMem_empty, iff_false]
    intro hj
    have hoj : o ≠ j := fun e => no_self_link hc0 hN o (e ▸ hj)
    have hleaf := strict_target_leaf hc0.le h hoj hj
    set g' := Function.update g o ((g o).erase j)
    have hsub : ∀ a b, (net g).Adj a b → s(a, b) ≠ s(o, j) → (net g').Adj a b := by
      intro a b hab hs
      rw [net_adj] at hab ⊢
      refine ⟨hab.1, ?_⟩
      rcases hab.2 with hb | ha
      · left
        by_cases hao : a = o
        · subst hao
          have hbj : b ≠ j := fun e => hs (by rw [e])
          simp [g', hbj, hb]
        · simpa [g', Function.update_of_ne hao] using hb
      · right
        by_cases hbo : b = o
        · subst hbo
          have haj : a ≠ j := fun e => hs (by rw [e, Sym2.eq_swap])
          simp [g', haj, ha]
        · simpa [g', Function.update_of_ne hbo] using ha
    have key : ∀ k, (net g).Reachable o k → k = j ∨ (net g').Reachable o k := by
      intro k hk
      rw [reachable_iff_reflTransGen] at hk
      induction hk with
      | refl => exact Or.inr (Reachable.refl _)
      | @tail a b _ hab ih =>
        rcases ih with rfl | ih
        · exact Or.inr (by rw [hleaf b hab])
        · by_cases hs : s(a, b) = s(o, j)
          · rcases Sym2.eq_iff.1 hs with ⟨-, hb⟩ | ⟨-, hb⟩
            · exact Or.inl hb
            · exact Or.inr (by rw [hb])
          · exact Or.inr (ih.trans (hsub a b hab hs).reachable)
    have hreach : reach g o ≤ reach g' o + 1 := by
      unfold reach
      refine (card_le_card (t := insert j (univ.filter ((net g').Reachable o)))
        fun k hk => ?_).trans (card_insert_le _ _)
      simp only [mem_filter, mem_univ, true_and] at hk
      rcases key k hk with rfl | hk'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (by simpa using hk')
    have hN' := hN o ((g o).erase j)
    unfold payoff at hN'
    simp only [g'] at hreach
    rw [Function.update_self, card_erase_of_mem hj] at hN'
    have := card_pos.2 ⟨j, hj⟩
    have hc' : (((g o).card - 1 : ℕ) : ℝ) = (g o).card - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc'] at hN'
    have h1 : ((reach g o : ℕ) : ℝ) ≤ reach (Function.update g o ((g o).erase j)) o + 1 := by
      exact_mod_cast hreach
    linarith
  · rintro rfl
    exact empty_strict hc

end BalaGoyal

end Econ
