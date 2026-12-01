/-
# The Myerson value: existence of a fair, component-balanced allocation rule

References. R. Myerson (1977), "Graphs and Cooperation in Games", *Mathematics
of Operations Research* 2(3); M. O. Jackson and A. Wolinsky (1996), *JET* 71(1),
§5 (cited descriptively; result numbers not checked against the text).

**Setting.** As in `MyersonValue.lean`, with a value function that depends only
on the coalition: a TU game `u : Finset V → ℝ` gives the worth `u C` of a
connected group `C` (Myerson's setting; Jackson–Wolinsky's value functions
`v g C` that also depend on the network are covered by `unique` but not by the
existence results here). For a network `g`, the **graph-restricted game**
`restrictGame u g S` is the sum of `u` over the pieces into which `g` splits
the coalition `S` (`compIn g S i`: the agents of `S` that `i` reaches by links
inside `S`; each piece `P` is counted once by giving each member `u P / |P|`).
The **Myerson value** is the Shapley value of the graph-restricted game.

**Results.**
* `myerson_balanced`: the Myerson value is component balanced (each component
  `C` of `g` receives exactly `u C`).
* `myerson_bonding`: it satisfies equal bonding (deleting a link changes the
  payoffs of its two ends by the same amount).
* `myerson_iff`: together with `unique` (`MyersonValue.lean`): an allocation
  rule is component balanced (for `u`) and satisfies equal bonding iff it is
  the Myerson value (Myerson 1977's characterization).
-/
module

public import EconLean.Networks.MyersonValue
public import EconLean.Cooperative.Shapley

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkAllocation

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Links of `g` inside the coalition `S`. -/
def rel (g : SimpleGraph V) (S : Finset V) : V → V → Prop :=
  fun a b => g.Adj a b ∧ a ∈ S ∧ b ∈ S

/-- The agents of `S` that `i` reaches using only links inside `S`. -/
def compIn (g : SimpleGraph V) (S : Finset V) (i : V) : Finset V :=
  S.filter (Relation.ReflTransGen (rel g S) i)

/-- The graph-restricted game: `u` summed over the pieces of `S` in `g`. -/
def restrictGame (u : Finset V → ℝ) (g : SimpleGraph V) : TUGame V :=
  fun S => ∑ i ∈ S, u (compIn g S i) / (compIn g S i).card

/-- The **Myerson value**. -/
def myerson (u : Finset V → ℝ) (g : SimpleGraph V) (i : V) : ℝ :=
  shapley (restrictGame u g) i

omit [Fintype V] in
theorem reachable_of_rel {g : SimpleGraph V} {S : Finset V} {a b : V}
    (h : Relation.ReflTransGen (rel g S) a b) : g.Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih => exact ih.trans hbc.1.reachable

theorem mem_comp {g : SimpleGraph V} {i j : V} : j ∈ comp g i ↔ g.Reachable i j := by
  simp [comp]

theorem comp_eq_of_mem {g : SimpleGraph V} {i j : V} (h : j ∈ comp g i) :
    comp g j = comp g i := by
  have hr := mem_comp.1 h
  ext x
  simp only [mem_comp]
  exact ⟨fun h' => hr.trans h', fun h' => hr.symm.trans h'⟩

omit [Fintype V] in
theorem restrict_congr (u : Finset V → ℝ) {g g' : SimpleGraph V} {S : Finset V}
    (h : ∀ a ∈ S, ∀ b ∈ S, (g.Adj a b ↔ g'.Adj a b)) :
    restrictGame u g S = restrictGame u g' S := by
  have hrel : rel g S = rel g' S := by
    funext a b
    apply propext
    exact ⟨fun ⟨hab, ha, hb⟩ => ⟨(h a ha b hb).1 hab, ha, hb⟩,
      fun ⟨hab, ha, hb⟩ => ⟨(h a ha b hb).2 hab, ha, hb⟩⟩
  unfold restrictGame compIn
  rw [hrel]

/-- **Equal bonding** of the Myerson value. -/
theorem myerson_bonding (u : Finset V → ℝ) : EqualBonding (myerson u) := by
  intro g i j hij
  set g' := g.deleteEdges {s(i, j)}
  set w : TUGame V := restrictGame u g - restrictGame u g' with hw
  have hsplit : restrictGame u g = restrictGame u g' + w := by rw [hw]; abel
  have hzero : ∀ T : Finset V, (i ∉ T ∨ j ∉ T) → w T = 0 := by
    intro T hT
    rw [hw, Pi.sub_apply, sub_eq_zero]
    apply restrict_congr
    intro a ha b hb
    simp only [g', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · intro hab
      refine ⟨hab, fun he => ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exact fun h => h.1
  have hsym : IsSymmetricPair w i j := by
    intro S hi hj
    have hne : i ≠ j := g.ne_of_adj hij
    rw [hzero _ (Or.inr (by simp [hj, hne.symm])), hzero _ (Or.inl (by simp [hi, hne]))]
  unfold myerson
  rw [hsplit, shapley_add, Pi.add_apply, Pi.add_apply, shapley_symmetric hsym]
  ring

theorem path_inter {g : SimpleGraph V} {S : Finset V} {k m : V}
    (h : Relation.ReflTransGen (rel g S) k m) :
    Relation.ReflTransGen (rel g (S ∩ comp g k)) k m := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb : g.Reachable k b := reachable_of_rel hab
    refine ih.tail ⟨hbc.1, ?_, ?_⟩
    · exact mem_inter.2 ⟨hbc.2.1, mem_comp.2 hb⟩
    · exact mem_inter.2 ⟨hbc.2.2, mem_comp.2 (hb.trans hbc.1.reachable)⟩

omit [Fintype V] in
theorem path_mono {g : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) {a b : V}
    (h : Relation.ReflTransGen (rel g S) a b) : Relation.ReflTransGen (rel g T) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hST hbc.2.1, hST hbc.2.2⟩

theorem compIn_inter {g : SimpleGraph V} {S : Finset V} {k : V} :
    compIn g (S ∩ comp g k) k = compIn g S k := by
  ext m
  simp only [compIn, mem_filter, mem_inter]
  constructor
  · rintro ⟨⟨hm, -⟩, hp⟩
    exact ⟨hm, path_mono inter_subset_left hp⟩
  · rintro ⟨hm, hp⟩
    exact ⟨⟨hm, mem_comp.2 (reachable_of_rel hp)⟩, path_inter hp⟩

theorem path_of_reach {g : SimpleGraph V} {k m : V} (h : Relation.ReflTransGen g.Adj k m) :
    Relation.ReflTransGen (rel g (comp g k)) k m := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb : g.Reachable k b := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hab
    exact ih.tail ⟨hbc, mem_comp.2 hb, mem_comp.2 (hb.trans hbc.reachable)⟩

theorem mem_comp_iff {g : SimpleGraph V} {d k : V} : k ∈ comp g d ↔ comp g k = comp g d :=
  ⟨comp_eq_of_mem, fun h => h ▸ mem_comp.2 (SimpleGraph.Reachable.refl k)⟩

/-- The graph-restricted game splits along the components of `g`. -/
theorem restrict_decomp (u : Finset V → ℝ) (g : SimpleGraph V) (S : Finset V) :
    restrictGame u g S = ∑ D ∈ univ.image (comp g), restrictGame u g (S ∩ D) := by
  have hD : ∀ D ∈ univ.image (comp g), restrictGame u g (S ∩ D) =
      ∑ k ∈ S with comp g k = D, u (compIn g S k) / (compIn g S k).card := by
    intro D hD
    obtain ⟨d, -, rfl⟩ := mem_image.1 hD
    have hset : S ∩ comp g d = S.filter (fun k => comp g k = comp g d) := by
      ext k; simp only [mem_inter, mem_filter, mem_comp_iff]
    unfold restrictGame
    rw [hset]
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_filter.1 hk).2
    rw [← hset, ← hk', compIn_inter]
  rw [sum_congr rfl hD, sum_fiberwise_of_maps_to (fun k _ => mem_image_of_mem _ (mem_univ k))]
  rfl

/-- **Component balance** of the Myerson value. -/
theorem myerson_balanced (u : Finset V → ℝ) :
    ComponentBalanced (fun _ C => u C) (myerson u) := by
  intro g i
  set C := comp g i with hC
  let w : Finset V → TUGame V := fun D S => restrictGame u g (S ∩ D)
  have hsum : restrictGame u g = ∑ D ∈ univ.image (comp g), w D := by
    funext S
    rw [restrict_decomp, Finset.sum_apply]
  have hnull : ∀ D k, k ∉ D → shapley (w D) k = 0 := fun D k hk =>
    shapley_null fun S => by simp only [w, insert_inter_of_notMem hk]
  have hmy : ∀ k ∈ C, myerson u g k = shapley (w C) k := by
    intro k hk
    unfold myerson
    rw [hsum, shapley_axioms.map_sum, Finset.sum_apply]
    refine sum_eq_single C (fun D hD hne => hnull D k fun hkD => hne ?_) (fun h => ?_)
    · obtain ⟨d, -, rfl⟩ := mem_image.1 hD
      rw [← mem_comp_iff.1 hkD, mem_comp_iff.1 hk]
    · exact absurd (mem_image_of_mem _ (mem_univ i)) h
  have hcompIn : ∀ k ∈ C, compIn g C k = C := by
    intro k hk
    have hkC : comp g k = C := comp_eq_of_mem hk
    ext m
    simp only [compIn, mem_filter, and_iff_left_iff_imp]
    intro hm
    have hr : g.Reachable k m := (mem_comp.1 hk).symm.trans (mem_comp.1 hm)
    have := path_of_reach ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hr)
    rwa [hkC] at this
  have hval : restrictGame u g C = u C := by
    unfold restrictGame
    rw [sum_congr rfl fun k hk => by rw [hcompIn k hk], sum_const, nsmul_eq_mul]
    have : (C.card : ℝ) ≠ 0 := by
      have : i ∈ C := mem_comp.2 (SimpleGraph.Reachable.refl i)
      exact_mod_cast (card_pos.2 ⟨i, this⟩).ne'
    field_simp
  show ∑ k ∈ C, myerson u g k = u C
  rw [sum_congr rfl hmy, sum_subset (subset_univ C) fun k _ hk => hnull C k hk,
    shapley_efficient]
  simp only [w, univ_inter, empty_inter]
  rw [hval]
  simp [restrictGame]

/-- **Myerson's characterization**: an allocation rule is component balanced and satisfies
equal bonding iff it is the Myerson value. -/
theorem myerson_iff (u : Finset V → ℝ) (Y : SimpleGraph V → V → ℝ) :
    (ComponentBalanced (fun _ C => u C) Y ∧ EqualBonding Y) ↔ Y = myerson u := by
  constructor
  · rintro ⟨hb, he⟩
    exact unique hb he (myerson_balanced u) (myerson_bonding u)
  · rintro rfl
    exact ⟨myerson_balanced u, myerson_bonding u⟩

end NetworkAllocation

end Econ
