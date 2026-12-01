/-
# Bala–Goyal network formation: the two-way flow model

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §4 (two-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

**Model.** Each of `n` agents `Fin n` chooses a set `gᵢ` of agents to link to
and pays `c` per link it sponsors. A link `ij` (sponsored by either end) is
undirected for the flow of information (`net`). Agent `i` gets one unit from
every agent it is connected to, itself included (`reach`), so
`payoffᵢ(g) = reachᵢ(g) − c |gᵢ|`. A profile is a **Nash network** if no agent
gains by unilaterally changing its own set of links (`IsNash`). Unlike BG,
an agent may list itself in `gᵢ`; such a self-link costs `c` and brings
nothing, so for `c > 0` it never occurs in a Nash network.

**Results.**
* `connected_of_nash`: if `c < 1`, every Nash network is connected (an agent
  could link to someone in another component and gain at least `1 − c`).
* `not_nash_of_redundant`: if `c > 0` and `i` sponsors a link to `j` that `i`
  could drop while staying connected to `j`, the profile is not Nash.
  Consequences: in a Nash network every link is a bridge
  (`bridge_of_nash`), so the network is a forest (`nash_forest`), no link is
  sponsored by both ends (`no_double_link`), and for `0 < c < 1` every Nash
  network is a tree, i.e. minimally connected (`nash_tree`). BG Proposition
  4.1 says more for `c ≥ 1`: a Nash network is empty or minimally connected;
  only the forest half of that is stated here.
* `centerStar_nash`: for `0 ≤ c ≤ 1` the center-sponsored star (the center
  links to everyone, nobody else sponsors) is a Nash network.
* `empty_nash_iff`: with `n ≥ 2`, the empty network is Nash iff `c ≥ 1`.

Strict Nash networks and the periphery-sponsored star are in
`BalaGoyalStrict.lean`. Not formalized: the one-way flow model (wheels),
decay, and dynamics.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyal

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ}

/-- A strategy profile: the set of agents each agent links to. -/
abbrev Profile (n : ℕ) := Fin n → Finset (Fin n)

/-- The undirected network of links (sponsored by either end). -/
def net (g : Profile n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i j => j ∈ g i

theorem net_adj {g : Profile n} {a b : Fin n} :
    (net g).Adj a b ↔ a ≠ b ∧ (b ∈ g a ∨ a ∈ g b) := by
  simp [net, fromRel_adj]

/-- Number of agents `i` is connected to, itself included. -/
def reach (g : Profile n) (i : Fin n) : ℕ := (univ.filter ((net g).Reachable i)).card

/-- Payoff: agents reached minus link costs. -/
def payoff (c : ℝ) (g : Profile n) (i : Fin n) : ℝ := reach g i - c * (g i).card

/-- Nash network: no agent gains by changing its own links. -/
def IsNash (c : ℝ) (g : Profile n) : Prop :=
  ∀ i s, payoff c (Function.update g i s) i ≤ payoff c g i

theorem net_mono {g g' : Profile n} (h : ∀ a, g a ⊆ g' a) : net g ≤ net g' := by
  intro a b hab
  rw [net_adj] at hab ⊢
  rcases hab with ⟨hne, hb | ha⟩
  · exact ⟨hne, Or.inl (h a hb)⟩
  · exact ⟨hne, Or.inr (h b ha)⟩

theorem reach_mono {g g' : Profile n} (h : net g ≤ net g') (i : Fin n) :
    reach g i ≤ reach g' i := by
  unfold reach
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.mono h

theorem reach_le (g : Profile n) (i : Fin n) : reach g i ≤ n := by
  unfold reach
  exact (card_filter_le _ _).trans (by simp)

/-- If only `i` sponsors links, `i` reaches only itself and its own targets. -/
theorem reach_le_solo {g : Profile n} {i : Fin n} (h : ∀ k, k ≠ i → g k = ∅) :
    reach g i ≤ ((g i).erase i).card + 1 := by
  have hcl : ∀ k, (net g).Reachable i k → k = i ∨ k ∈ g i := by
    intro k hk
    rw [reachable_iff_reflTransGen] at hk
    induction hk with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rw [net_adj] at hab
      rcases hab.2 with hb | ha
      · by_cases hai : a = i
        · subst hai; exact Or.inr hb
        · simp [h a hai] at hb
      · by_cases hbi : b = i
        · exact Or.inl hbi
        · simp [h b hbi] at ha
  unfold reach
  refine (card_le_card fun k hk => ?_).trans (card_insert_le i ((g i).erase i))
  simp only [mem_filter, mem_univ, true_and] at hk
  rcases hcl k hk with rfl | hk'
  · exact mem_insert_self _ _
  · by_cases hki : k = i
    · rw [hki]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.2 ⟨hki, hk'⟩)

/-! ### Nash networks are connected for `c < 1` -/

/-- **Connectedness** (BG): if `c < 1`, in a Nash network all agents are
connected. -/
theorem connected_of_nash {c : ℝ} (hc : c < 1) {g : Profile n} (h : IsNash c g)
    (i j : Fin n) : (net g).Reachable i j := by
  by_contra hij
  have hne : i ≠ j := fun e => hij (e ▸ Reachable.refl _)
  set g' := Function.update g i (insert j (g i))
  have hsub : ∀ a, g a ⊆ g' a := fun a => by
    by_cases ha : a = i
    · subst ha; simp [g', subset_insert]
    · simp [g', Function.update_of_ne ha]
  have hle := net_mono hsub
  have hadj : (net g').Adj i j := net_adj.2 ⟨hne, Or.inl (by simp [g'])⟩
  have hreach : reach g i + 1 ≤ reach g' i := by
    unfold reach
    have : insert j (univ.filter ((net g).Reachable i)) ⊆ univ.filter ((net g').Reachable i) := by
      intro k hk
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hk
      · exact hadj.reachable
      · exact hk.mono hle
    have := card_le_card this
    rwa [card_insert_of_notMem (by simpa using hij)] at this
  have hcost : (g' i).card ≤ (g i).card + 1 := by
    simp only [g', Function.update_self]; exact card_insert_le _ _
  have hN := h i (insert j (g i))
  unfold payoff at hN
  have h1 : ((reach g i : ℕ) : ℝ) + 1 ≤ reach g' i := by exact_mod_cast hreach
  have h2 : ((g' i).card : ℝ) ≤ (g i).card + 1 := by exact_mod_cast hcost
  have hc0 : 0 ≤ c ∨ c < 0 := le_or_gt 0 c
  rcases hc0 with hc0 | hc0
  · have := mul_le_mul_of_nonneg_left h2 hc0
    simp only [g'] at h1 this
    linarith
  · have hsub' : ((g i).card : ℝ) ≤ (g' i).card := by exact_mod_cast card_le_card (hsub i)
    have := mul_le_mul_of_nonpos_left hsub' hc0.le
    simp only [g'] at h1 this
    linarith

/-! ### Redundant links -/

/-- **No redundant links** (BG): if `c > 0` and `i` sponsors a link to `j`, and
`i` stays connected to `j` after dropping it, the profile is not Nash. -/
theorem not_nash_of_redundant {c : ℝ} (hc : 0 < c) {g : Profile n} {i j : Fin n}
    (hj : j ∈ g i) (hr : (net (Function.update g i ((g i).erase j))).Reachable i j) :
    ¬ IsNash c g := by
  intro h
  set g' := Function.update g i ((g i).erase j)
  have hsame : ∀ k, (net g).Reachable i k → (net g').Reachable i k := by
    intro k hk
    rw [reachable_iff_reflTransGen] at hk
    induction hk with
    | refl => exact Reachable.refl _
    | @tail a b _ hab ih =>
      by_cases had : (net g').Adj a b
      · exact ih.trans had.reachable
      · rw [net_adj] at hab had
        push Not at had
        have hab' := hab
        rcases hab.2 with hb | ha
        · have : ¬ b ∈ g' a := fun h' => had hab.1 |>.1 h'
          by_cases hai : a = i
          · subst hai
            have hbj : b = j := by
              by_contra hbj
              exact this (by simp [g', mem_erase, hbj, hb])
            rw [hbj]; exact hr
          · exact absurd (by simpa [g', Function.update_of_ne hai] using hb) this
        · have : ¬ a ∈ g' b := fun h' => (had hab.1).2 h'
          by_cases hbi : b = i
          · rw [hbi]
          · exact absurd (by simpa [g', Function.update_of_ne hbi] using ha) this
  have hreach : reach g i ≤ reach g' i := by
    unfold reach
    exact card_le_card fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hsame k hk
  have hcost : (g' i).card + 1 = (g i).card := by
    simp only [g', Function.update_self]; exact card_erase_add_one hj
  have hN := h i ((g i).erase j)
  unfold payoff at hN
  have h1 : ((reach g i : ℕ) : ℝ) ≤ reach g' i := by exact_mod_cast hreach
  have h2 : ((g' i).card : ℝ) + 1 = (g i).card := by exact_mod_cast hcost
  simp only [g'] at h1 h2
  nlinarith

/-- **Every link of a Nash network is a bridge** (`c > 0`). -/
theorem bridge_of_nash {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) {i j : Fin n}
    (hj : j ∈ g i) : ¬ ((net g).deleteEdges {s(i, j)}).Reachable i j := by
  intro hr
  apply not_nash_of_redundant hc hj _ h
  refine hr.mono fun a b hab => ?_
  rw [deleteEdges_adj, net_adj] at hab
  rw [net_adj]
  obtain ⟨⟨hne, hb | ha⟩, hnot⟩ := hab
  · refine ⟨hne, Or.inl ?_⟩
    by_cases hai : a = i
    · subst hai
      have : b ≠ j := fun e => hnot (by simp [e])
      simp [Function.update_self, mem_erase, this, hb]
    · simpa [Function.update_of_ne hai] using hb
  · refine ⟨hne, Or.inr ?_⟩
    by_cases hbi : b = i
    · subst hbi
      have : a ≠ j := fun e => hnot (by simp [e, Sym2.eq_swap])
      simp [Function.update_self, mem_erase, this, ha]
    · simpa [Function.update_of_ne hbi] using ha

/-- **No link is paid for twice** in a Nash network (`c > 0`). -/
theorem no_double_link {c : ℝ} (hc : 0 < c) {g : Profile n} (h : IsNash c g) {i j : Fin n}
    (hij : i ≠ j) (hj : j ∈ g i) : i ∉ g j := by
  intro hi
  apply not_nash_of_redundant hc hj _ h
  refine (net_adj.2 ⟨hij, Or.inr ?_⟩).reachable
  simpa [Function.update_of_ne hij.symm] using hi

/-- **Nash networks are forests** (`c > 0`): every link is a bridge. -/
theorem nash_forest {c : ℝ} (hc0 : 0 < c) {g : Profile n} (h : IsNash c g) :
    (net g).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.2 fun v w hvw => ?_
  rw [isBridge_iff]
  rcases (net_adj.1 hvw).2 with hw | hv
  · exact bridge_of_nash hc0 h hw
  · intro hr
    apply bridge_of_nash hc0 h hv
    rw [Sym2.eq_swap]
    exact hr.symm

/-- **Nash networks are minimally connected** (`0 < c < 1`): connected and
acyclic, i.e. trees. -/
theorem nash_tree {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {g : Profile n} (h : IsNash c g) :
    (∀ i j, (net g).Reachable i j) ∧ (net g).IsAcyclic :=
  ⟨connected_of_nash hc1 h, nash_forest hc0 h⟩

/-! ### Stars and the empty network -/

/-- The center-sponsored star: `o` links to everyone, nobody else sponsors. -/
def centerStar (o : Fin n) : Profile n := fun k => if k = o then univ.erase o else ∅

theorem reach_centerStar (o i : Fin n) : reach (centerStar o) i = n := by
  have hadj : ∀ k, k ≠ o → (net (centerStar o)).Adj o k := fun k hk =>
    net_adj.2 ⟨hk.symm, Or.inl (by simp [centerStar, hk])⟩
  have hro : ∀ k, (net (centerStar o)).Reachable o k := fun k => by
    by_cases hk : k = o
    · rw [hk]
    · exact (hadj k hk).reachable
  unfold reach
  rw [filter_true_of_mem fun k _ => (hro i).symm.trans (hro k), card_univ, Fintype.card_fin]

/-- **The center-sponsored star is Nash** for `0 ≤ c ≤ 1`. -/
theorem centerStar_nash {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (o : Fin n) :
    IsNash c (centerStar o) := by
  intro i s
  unfold payoff
  rw [reach_centerStar]
  by_cases hi : i = o
  · subst hi
    have hsolo : ∀ k, k ≠ i → Function.update (centerStar i) i s k = ∅ := fun k hk => by
      simp [centerStar, hk]
    have h1 := reach_le_solo hsolo
    simp only [Function.update_self] at h1 ⊢
    have h2 : (s.erase i).card ≤ n - 1 := by
      have := card_le_card (erase_subset_erase i (subset_univ s))
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have h3 : (s.erase i).card ≤ s.card := card_le_card (erase_subset _ _)
    have hn : 1 ≤ n := i.pos
    have h1' : ((reach (Function.update (centerStar i) i s) i : ℕ) : ℝ) ≤
        (s.erase i).card + 1 := by exact_mod_cast h1
    have h2' : ((s.erase i).card : ℝ) ≤ n - 1 := by
      have : (((s.erase i).card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sub hn, Nat.cast_one] at this
    have h3' : ((s.erase i).card : ℝ) ≤ s.card := by exact_mod_cast h3
    have hc : ((centerStar i i).card : ℝ) = n - 1 := by
      simp only [centerStar, ite_true]
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hn,
        Nat.cast_one]
    rw [hc]
    nlinarith
  · have hc : (centerStar o i).card = 0 := by simp [centerStar, hi]
    have h1 : ((reach (Function.update (centerStar o) i s) i : ℕ) : ℝ) ≤ n := by
      exact_mod_cast reach_le _ i
    rw [hc]
    simp only [Function.update_self, Nat.cast_zero, mul_zero, sub_zero]
    have : 0 ≤ c * (s.card : ℝ) := by positivity
    linarith

/-- **The empty network** is Nash iff `c ≥ 1` (with at least two agents). -/
theorem empty_nash_iff {c : ℝ} (hn : 2 ≤ n) : IsNash c (fun _ : Fin n => ∅) ↔ 1 ≤ c := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hr := connected_of_nash hc h ⟨0, by omega⟩ ⟨1, by omega⟩
    have hbot : net (fun _ : Fin n => (∅ : Finset (Fin n))) = ⊥ := by
      ext a b; simp [net_adj]
    rw [hbot, reachable_bot] at hr
    simp at hr
  · intro hc i s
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
    unfold payoff
    rw [h0]
    simp only [Function.update_self, card_empty, Nat.cast_zero, mul_zero, sub_zero,
      Nat.cast_one]
    have h1' : ((reach (Function.update (fun _ : Fin n => (∅ : Finset (Fin n))) i s) i : ℕ) : ℝ)
        ≤ (s.erase i).card + 1 := by exact_mod_cast h1
    have h3' : ((s.erase i).card : ℝ) ≤ s.card := by exact_mod_cast card_le_card (erase_subset _ _)
    nlinarith

end BalaGoyal

end Econ
