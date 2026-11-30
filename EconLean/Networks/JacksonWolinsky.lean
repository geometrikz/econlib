/-
# Network formation: the Jackson–Wolinsky connections model

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71, §3 (the symmetric connections model),
Propositions 1 and 2; M. O. Jackson (2008), *Social and Economic Networks*,
§6.3.

**Model.** `n` agents `Fin n` form an undirected network `G`. Agent `i`
gets `δ^{d(i,j)}` from every agent `j ≠ i` it is connected to (`d` the
shortest-path distance; nothing from agents in other components) and pays
`c` for each of its own links (`utility`). This is JW's symmetric
connections model with `w_ij = 1`, `c_ij = c`; their self-value `w_ii` is
set to `0`, which shifts every utility by a constant. Total value is
`value G = ∑ᵢ uᵢ(G)`. `G` is **pairwise stable** (`IsPairwiseStable`) if no
agent gains by cutting one of its links, and no missing link would make one
endpoint strictly better off without making the other strictly worse off.
Distances use Mathlib's `SimpleGraph.dist`; the `Reachable` guard keeps
disconnected pairs at `0`.

**Results.** Each theorem states its own bound on `n` (several need none).
JW assume `0 < δ < 1`; only the efficiency results here need `0 ≤ δ ≤ 1`,
and the stability results hold for every real `δ`. JW state open parameter
ranges; the closed ranges below are slightly stronger (at a boundary the
relevant agent is indifferent, which the weak inequalities allow).
* Efficiency of the complete network (JW Proposition 1(i)):
  `value_le_top` (if `c ≤ δ − δ²` the complete network has the largest
  value), `value_lt_top` (strictly larger than any other network if
  `c < δ − δ²`), and `top_efficient_iff` (the complete network is efficient
  iff `c ≤ δ − δ²`, via `value_cutTop`: deleting one link changes the value by
  `2(δ² − δ + c)`).
* Stability (JW Proposition 2): the complete network is pairwise stable iff
  `c ≤ δ − δ²` (`top_stable_iff`); the empty network is pairwise stable iff
  `δ ≤ c` (`bot_stable_iff`, `n ≥ 2`); the star is pairwise stable when
  `δ − δ² ≤ c ≤ δ` (`star_stable`) and is not when `c > δ`
  (`star_not_stable`, `n ≥ 2`).
* **Stability vs efficiency** (`tension`): if `δ < c < δ + (n − 2)δ²/2` the
  empty network is pairwise stable and the star is not, although the star has
  strictly higher total value (`value_star`, `value_bot`). JW show the star
  is the unique efficient network in this range; that efficiency claim (which
  needs a comparison with all networks) is **not** formalized here, only that
  the pairwise stable empty network is strictly worse than the star.
* Non-vacuity: `tension_example` (`n = 3`, `δ = 1/2`, `c = 9/16`),
  `star_stable_example` (`c = 1/3`), `top_unique_example` (`c = 1/8`).

Not formalized here: the unique efficiency of the star (JW Proposition 1(ii);
see `JacksonWolinskyEfficiency.lean` and `JacksonWolinskyStar.lean`). The unique efficiency of the empty network
for `c > δ + (n − 2)δ²/2` (Proposition 1(iii)) is in
`JacksonWolinskyHighCost.lean`. The
uniqueness of the complete network as pairwise stable network when
`c < δ − δ²` and the no-leaf result for `c > δ` (Proposition 2(i), (iii)) are
in `JacksonWolinskyUnique.lean`, for `0 ≤ δ ≤ 1`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Econ

namespace JacksonWolinsky

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ}

/-- What `i` gets from `j`: `δ ^ d(i,j)` if they are connected, else `0`. -/
def benefit (G : SimpleGraph (Fin n)) (δ : ℝ) (i j : Fin n) : ℝ :=
  if G.Reachable i j then δ ^ G.dist i j else 0

/-- `i`'s net payoff from `j`: benefit minus the link cost if they are linked. -/
def pay (G : SimpleGraph (Fin n)) (δ c : ℝ) (i j : Fin n) : ℝ :=
  benefit G δ i j - if G.Adj i j then c else 0

/-- Connections-model utility of agent `i`. -/
def utility (G : SimpleGraph (Fin n)) (δ c : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, pay G δ c i j

/-- Total value of a network. -/
def value (G : SimpleGraph (Fin n)) (δ c : ℝ) : ℝ := ∑ i, utility G δ c i

/-- Pairwise stability (Jackson–Wolinsky): no agent gains by cutting a link (the
condition is imposed for every ordered adjacent pair, so for both endpoints), and
for every missing link, if one endpoint strictly gains from adding it then the
other strictly loses. -/
def IsPairwiseStable (G : SimpleGraph (Fin n)) (δ c : ℝ) : Prop :=
  (∀ i j, G.Adj i j → utility (G.deleteEdges {s(i, j)}) δ c i ≤ utility G δ c i) ∧
  ∀ i j, i ≠ j → ¬ G.Adj i j → utility G δ c i < utility (G ⊔ edge i j) δ c i →
    utility (G ⊔ edge i j) δ c j < utility G δ c j

/-- The star with center `o`. -/
def star (o : Fin n) : SimpleGraph (Fin n) := fromRel fun a _ => a = o

theorem star_adj {o a b : Fin n} : (star o).Adj a b ↔ a ≠ b ∧ (a = o ∨ b = o) := by
  simp [star, fromRel_adj]

/-! ### Distances and payoffs -/

/-- Reachability stays inside a set closed under adjacency. -/
theorem reach_closed {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hS : ∀ a b, G.Adj a b → a ∈ S → b ∈ S) {a b : Fin n} (ha : a ∈ S)
    (h : G.Reachable a b) : b ∈ S := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hS _ _ hbc ih

theorem pay_of_adj {G : SimpleGraph (Fin n)} {δ c : ℝ} {i j : Fin n} (h : G.Adj i j) :
    pay G δ c i j = δ - c := by
  simp [pay, benefit, h.reachable, dist_eq_one_iff_adj.2 h, h]

theorem pay_two {G : SimpleGraph (Fin n)} {δ c : ℝ} {i j k : Fin n} (hij : i ≠ j)
    (hn : ¬ G.Adj i j) (h1 : G.Adj i k) (h2 : G.Adj k j) : pay G δ c i j = δ ^ 2 := by
  have hr : G.Reachable i j := h1.reachable.trans h2.reachable
  have hle : G.dist i j ≤ 2 := by
    have := dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    simpa using this
  have h0 : G.dist i j ≠ 0 := fun h => hij (hr.dist_eq_zero_iff.1 h)
  have h1' : G.dist i j ≠ 1 := fun h => hn (dist_eq_one_iff_adj.1 h)
  have : G.dist i j = 2 := by omega
  simp [pay, benefit, hr, this, hn]

theorem pay_unreach {G : SimpleGraph (Fin n)} {δ c : ℝ} {i j : Fin n}
    (h : ¬ G.Reachable i j) : pay G δ c i j = 0 := by
  have hn : ¬ G.Adj i j := fun ha => h ha.reachable
  simp [pay, benefit, h, hn]

theorem pay_le {G : SimpleGraph (Fin n)} {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i j : Fin n}
    (hij : i ≠ j) (hn : ¬ G.Adj i j) : pay G δ c i j ≤ δ ^ 2 := by
  simp only [pay, benefit, hn, ite_false, sub_zero]
  split_ifs with hr
  · have h0 : G.dist i j ≠ 0 := fun h => hij (hr.dist_eq_zero_iff.1 h)
    have h1' : G.dist i j ≠ 1 := fun h => hn (dist_eq_one_iff_adj.1 h)
    exact pow_le_pow_of_le_one hδ0 hδ1 (by omega)
  · positivity

/-! ### Counting -/

theorem sum_const_erase (i : Fin n) (a : ℝ) :
    ∑ _k ∈ univ.erase i, a = ((n : ℝ) - 1) * a := by
  have hn : 1 ≤ n := i.pos
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]

theorem sum_const_erase2 {i j : Fin n} (hij : j ≠ i) (a : ℝ) :
    ∑ _k ∈ (univ.erase i).erase j, a = ((n : ℝ) - 2) * a := by
  have hv : j.val ≠ i.val := fun h => hij (Fin.ext h)
  have hn : 2 ≤ n := by omega
  rw [sum_const, card_erase_of_mem (mem_erase.2 ⟨hij, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast; ring

theorem utility_split (G : SimpleGraph (Fin n)) (δ c : ℝ) {i j : Fin n} (hij : j ≠ i) :
    utility G δ c i = pay G δ c i j + ∑ k ∈ (univ.erase i).erase j, pay G δ c i k :=
  (add_sum_erase _ _ (mem_erase.2 ⟨hij, mem_univ _⟩)).symm

theorem exists_third (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
    by_cases hk : k = i
    · simp [hk]
    · simp [h k hk]
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at this
  have := card_le_two (a := i) (b := j)
  omega

/-! ### The complete network -/

theorem utility_top (δ c : ℝ) (i : Fin n) :
    utility (⊤ : SimpleGraph (Fin n)) δ c i = ((n : ℝ) - 1) * (δ - c) := by
  rw [utility, ← sum_const_erase i]
  exact sum_congr rfl fun k hk => pay_of_adj ((top_adj _ _).2 (mem_erase.1 hk).1.symm)

theorem value_top (δ c : ℝ) :
    value (⊤ : SimpleGraph (Fin n)) δ c = n * (((n : ℝ) - 1) * (δ - c)) := by
  simp [value, utility_top]

/-- If `c ≤ δ − δ²`, the complete network has the largest total value. -/
theorem value_le_top {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : c ≤ δ - δ ^ 2)
    (G : SimpleGraph (Fin n)) : value G δ c ≤ value (⊤ : SimpleGraph (Fin n)) δ c := by
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hji := (mem_erase.1 hj).1
  rw [pay_of_adj ((top_adj _ _).2 hji.symm)]
  by_cases ha : G.Adj i j
  · rw [pay_of_adj ha]
  · linarith [pay_le (c := c) hδ0 hδ1 hji.symm ha]

/-- If `c < δ − δ²`, the complete network is the unique efficient network. -/
theorem value_lt_top {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : c < δ - δ ^ 2)
    {G : SimpleGraph (Fin n)} (hG : G ≠ ⊤) : value G δ c < value (⊤ : SimpleGraph (Fin n)) δ c := by
  obtain ⟨i, j, hij, hn⟩ : ∃ i j, i ≠ j ∧ ¬ G.Adj i j := by
    by_contra hc
    push Not at hc
    exact hG (eq_top_iff.2 fun a b hab => hc a b hab)
  have hle : ∀ i, ∀ j ∈ univ.erase i, pay G δ c i j ≤ pay ⊤ δ c i j := fun i j hj => by
    have hji := (mem_erase.1 hj).1
    rw [pay_of_adj ((top_adj _ _).2 hji.symm)]
    by_cases ha : G.Adj i j
    · rw [pay_of_adj ha]
    · linarith [pay_le (c := c) hδ0 hδ1 hji.symm ha]
  refine sum_lt_sum (fun i _ => sum_le_sum (hle i)) ⟨i, mem_univ _, ?_⟩
  refine sum_lt_sum (hle i) ⟨j, mem_erase.2 ⟨hij.symm, mem_univ _⟩, ?_⟩
  rw [pay_of_adj ((top_adj _ _).2 hij)]
  linarith [pay_le (c := c) hδ0 hδ1 hij hn]

/-- The complete network with the link `ij` deleted. -/
def cutTop (i j : Fin n) : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(i, j)}

theorem cutTop_adj {i j a b : Fin n} :
    (cutTop i j).Adj a b ↔ a ≠ b ∧ ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
  simp [cutTop, deleteEdges_adj]

theorem cutTop_comm (i j : Fin n) : cutTop i j = cutTop j i := by
  simp [cutTop, Sym2.eq_swap]

theorem utility_cutTop_left (hn : 3 ≤ n) {δ c : ℝ} {i j : Fin n} (hij : i ≠ j) :
    utility (cutTop i j) δ c i = δ ^ 2 + ((n : ℝ) - 2) * (δ - c) := by
  rw [utility_split _ _ _ hij.symm, ← sum_const_erase2 hij.symm]
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  congr 1
  · exact pay_two hij (by simp [cutTop_adj]) (k := k)
      (cutTop_adj.2 ⟨hki.symm, by tauto⟩) (cutTop_adj.2 ⟨hkj, by tauto⟩)
  · refine sum_congr rfl fun l hl => ?_
    have hlj := (mem_erase.1 hl).1
    have hli := (mem_erase.1 (mem_erase.1 hl).2).1
    exact pay_of_adj (cutTop_adj.2 ⟨hli.symm, by tauto⟩)

theorem utility_cutTop_other {δ c : ℝ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    utility (cutTop i j) δ c k = ((n : ℝ) - 1) * (δ - c) := by
  rw [utility, ← sum_const_erase k]
  refine sum_congr rfl fun l hl => pay_of_adj (cutTop_adj.2 ⟨(mem_erase.1 hl).1.symm, by tauto⟩)

/-- Deleting one link of the complete network changes total value by `2(δ² − δ + c)`. -/
theorem value_cutTop (hn : 3 ≤ n) (δ c : ℝ) {i j : Fin n} (hij : i ≠ j) :
    value (cutTop i j) δ c = value (⊤ : SimpleGraph (Fin n)) δ c + 2 * (δ ^ 2 - δ + c) := by
  have hsplit : ∀ G : SimpleGraph (Fin n), value G δ c =
      utility G δ c i + utility G δ c j + ∑ k ∈ (univ.erase i).erase j, utility G δ c k := by
    intro G
    rw [value, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm,
      mem_univ j⟩), add_assoc]
  rw [hsplit, hsplit ⊤, utility_cutTop_left hn hij, cutTop_comm, utility_cutTop_left hn hij.symm,
    utility_top, utility_top]
  have : ∑ k ∈ (univ.erase i).erase j, utility (cutTop j i) δ c k =
      ∑ k ∈ (univ.erase i).erase j, utility (⊤ : SimpleGraph (Fin n)) δ c k := by
    refine sum_congr rfl fun k hk => ?_
    rw [utility_cutTop_other (mem_erase.1 hk).1 (mem_erase.1 (mem_erase.1 hk).2).1, utility_top]
  rw [this]
  ring

/-- **Efficiency of the complete network** (JW Proposition 1(i)): with at least
three agents, the complete network is efficient iff `c ≤ δ − δ²`. -/
theorem top_efficient_iff (hn : 3 ≤ n) {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ G : SimpleGraph (Fin n), value G δ c ≤ value (⊤ : SimpleGraph (Fin n)) δ c) ↔ c ≤ δ - δ ^ 2 := by
  refine ⟨fun h => ?_, fun h G => value_le_top hδ0 hδ1 h G⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have := h (cutTop ⟨0, by omega⟩ ⟨1, by omega⟩)
  rw [value_cutTop hn δ c h01] at this
  linarith

/-- **Stability of the complete network** (JW Proposition 2): with at least
three agents, the complete network is pairwise stable iff `c ≤ δ − δ²`. -/
theorem top_stable_iff (hn : 3 ≤ n) {δ c : ℝ} :
    IsPairwiseStable (⊤ : SimpleGraph (Fin n)) δ c ↔ c ≤ δ - δ ^ 2 := by
  have key : ∀ i j : Fin n, i ≠ j →
      utility ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(i, j)}) δ c i =
        utility ⊤ δ c i + (δ ^ 2 - δ + c) := fun i j hij => by
    rw [← cutTop, utility_cutTop_left hn hij, utility_top]; ring
  constructor
  · rintro ⟨h1, -⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have := h1 _ _ ((top_adj _ _).2 h01)
    rw [key _ _ h01] at this
    linarith
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij hn' => absurd ((top_adj _ _).2 hij) hn'⟩
    rw [key _ _ ((top_adj _ _).1 hij)]
    linarith

/-! ### The empty network -/

theorem utility_bot (δ c : ℝ) (i : Fin n) : utility (⊥ : SimpleGraph (Fin n)) δ c i = 0 := by
  refine sum_eq_zero fun j hj => pay_unreach fun hr => (mem_erase.1 hj).1 ?_
  have := reach_closed (S := {i}) (fun a b hab => by simp at hab) rfl hr
  simpa using this

theorem value_bot (δ c : ℝ) : value (⊥ : SimpleGraph (Fin n)) δ c = 0 := by
  simp [value, utility_bot]

theorem utility_edge {δ c : ℝ} {i j : Fin n} (hij : i ≠ j) :
    utility (edge i j) δ c i = δ - c := by
  rw [utility_split _ _ _ hij.symm, pay_of_adj ((edge_adj _ _ _ _).2 ⟨by tauto, hij⟩)]
  have : ∑ k ∈ (univ.erase i).erase j, pay (edge i j) δ c i k = 0 := by
    refine sum_eq_zero fun k hk => pay_unreach fun hr => ?_
    have hkj := (mem_erase.1 hk).1
    have hki := (mem_erase.1 (mem_erase.1 hk).2).1
    have := reach_closed (S := {i, j}) (fun a b hab _ => by
      rw [edge_adj] at hab
      rcases hab.1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp) (by simp) hr
    simp at this
    tauto
  rw [this, add_zero]

/-- **Stability of the empty network** (JW Proposition 2): with at least two
agents, the empty network is pairwise stable iff `δ ≤ c`. -/
theorem bot_stable_iff (hn : 2 ≤ n) {δ c : ℝ} :
    IsPairwiseStable (⊥ : SimpleGraph (Fin n)) δ c ↔ δ ≤ c := by
  have key : ∀ i j : Fin n, i ≠ j → utility (⊥ ⊔ edge i j) δ c i = δ - c ∧
      utility (⊥ ⊔ edge i j) δ c j = δ - c := fun i j hij => by
    rw [bot_sup_eq]
    exact ⟨utility_edge hij, by rw [edge_comm]; exact utility_edge hij.symm⟩
  constructor
  · rintro ⟨-, h2⟩
    by_contra hlt
    push Not at hlt
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    obtain ⟨k1, k2⟩ := key _ _ h01
    have := h2 _ _ h01 (by simp) (by rw [k1, utility_bot]; linarith)
    rw [k2, utility_bot] at this
    linarith
  · intro h
    refine ⟨fun i j hij => by simp at hij, fun i j hij _ hgain => ?_⟩
    rw [(key i j hij).1, utility_bot] at hgain
    linarith

/-! ### The star -/

theorem utility_star_center (δ c : ℝ) (o : Fin n) :
    utility (star o) δ c o = ((n : ℝ) - 1) * (δ - c) := by
  rw [utility, ← sum_const_erase o]
  exact sum_congr rfl fun k hk => pay_of_adj (star_adj.2 ⟨(mem_erase.1 hk).1.symm, Or.inl rfl⟩)

theorem utility_star_leaf (δ c : ℝ) {o l : Fin n} (hl : l ≠ o) :
    utility (star o) δ c l = (δ - c) + ((n : ℝ) - 2) * δ ^ 2 := by
  rw [utility_split _ _ _ hl.symm, pay_of_adj (star_adj.2 ⟨hl, Or.inr rfl⟩),
    ← sum_const_erase2 hl.symm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hko := (mem_erase.1 hk).1
  have hkl := (mem_erase.1 (mem_erase.1 hk).2).1
  exact pay_two hkl.symm (by rw [star_adj]; tauto) (star_adj.2 ⟨hl, Or.inr rfl⟩)
    (star_adj.2 ⟨hko.symm, Or.inl rfl⟩)

/-- Total value of the star: `(n − 1)(2(δ − c) + (n − 2)δ²)`. -/
theorem value_star (δ c : ℝ) (o : Fin n) :
    value (star o) δ c = ((n : ℝ) - 1) * (2 * (δ - c) + ((n : ℝ) - 2) * δ ^ 2) := by
  rw [value, ← add_sum_erase _ _ (mem_univ o), utility_star_center]
  rw [sum_congr rfl fun l hl => utility_star_leaf δ c (mem_erase.1 hl).1, sum_const_erase]
  ring

/-- The star with the link `o l` deleted. -/
theorem cutStar_adj {o l a b : Fin n} :
    ((star o).deleteEdges {s(o, l)}).Adj a b ↔
      a ≠ b ∧ (a = o ∨ b = o) ∧ ¬ ((a = o ∧ b = l) ∨ (a = l ∧ b = o)) := by
  simp [deleteEdges_adj, star_adj]
  tauto

theorem utility_cutStar_center {δ c : ℝ} {o l : Fin n} (hl : l ≠ o) :
    utility ((star o).deleteEdges {s(o, l)}) δ c o = ((n : ℝ) - 2) * (δ - c) := by
  rw [utility_split _ _ _ hl, ← sum_const_erase2 hl]
  have h0 : pay ((star o).deleteEdges {s(o, l)}) δ c o l = 0 := by
    refine pay_unreach fun hr => ?_
    have := reach_closed (S := {x | x ≠ l}) (fun a b hab ha hb => by
      rw [cutStar_adj] at hab
      subst hb
      tauto) (show o ≠ l from hl.symm) hr
    exact this rfl
  rw [h0, zero_add]
  refine sum_congr rfl fun k hk => ?_
  have hkl := (mem_erase.1 hk).1
  have hko := (mem_erase.1 (mem_erase.1 hk).2).1
  exact pay_of_adj (cutStar_adj.2 ⟨hko.symm, Or.inl rfl, by tauto⟩)

theorem utility_cutStar_leaf {δ c : ℝ} {o l : Fin n} (hl : l ≠ o) :
    utility ((star o).deleteEdges {s(o, l)}) δ c l = 0 := by
  refine sum_eq_zero fun k hk => pay_unreach fun hr => (mem_erase.1 hk).1 ?_
  have := reach_closed (S := {l}) (fun a b hab ha => by
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    rw [cutStar_adj] at hab
    tauto) rfl hr
  simpa using this

/-- With `c > δ`, the star is not pairwise stable: the center gains by cutting a link. -/
theorem star_not_stable (hn : 2 ≤ n) {δ c : ℝ} (h : δ < c) (o : Fin n) :
    ¬ IsPairwiseStable (star o) δ c := by
  rintro ⟨h1, -⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ o := by
    by_cases ho : o.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => ho (by rw [← h])⟩
  have := h1 o l (star_adj.2 ⟨hl.symm, Or.inl rfl⟩)
  rw [utility_cutStar_center hl, utility_star_center] at this
  linarith

/-- Adding a link between two leaves changes the first leaf's utility by `δ − c − δ²`. -/
theorem utility_star_add {δ c : ℝ} {o l m : Fin n} (hl : l ≠ o) (hm : m ≠ o) (hlm : l ≠ m) :
    utility (star o ⊔ edge l m) δ c l = utility (star o) δ c l + (δ - c - δ ^ 2) := by
  have hadj : ∀ a b, (star o ⊔ edge l m).Adj a b ↔ (star o).Adj a b ∨
      (a ≠ b ∧ ((a = l ∧ b = m) ∨ (a = m ∧ b = l))) := fun a b => by
    rw [sup_adj, edge_adj]; tauto
  rw [utility_split _ _ _ hlm.symm, utility_split _ _ _ hlm.symm,
    pay_of_adj ((hadj l m).2 (Or.inr ⟨hlm, Or.inl ⟨rfl, rfl⟩⟩)),
    pay_two (k := o) hlm (by rw [star_adj]; tauto) (star_adj.2 ⟨hl, Or.inr rfl⟩)
      (star_adj.2 ⟨hm.symm, Or.inl rfl⟩)]
  have : ∑ k ∈ (univ.erase l).erase m, pay (star o ⊔ edge l m) δ c l k =
      ∑ k ∈ (univ.erase l).erase m, pay (star o) δ c l k := by
    refine sum_congr rfl fun k hk => ?_
    have hkm := (mem_erase.1 hk).1
    have hkl := (mem_erase.1 (mem_erase.1 hk).2).1
    by_cases hko : k = o
    · subst hko
      rw [pay_of_adj (star_adj.2 ⟨hl, Or.inr rfl⟩),
        pay_of_adj ((hadj _ _).2 (Or.inl (star_adj.2 ⟨hl, Or.inr rfl⟩)))]
    · have hn1 : ¬ (star o).Adj l k := by rw [star_adj]; tauto
      have hn2 : ¬ (star o ⊔ edge l m).Adj l k := by rw [hadj]; tauto
      rw [pay_two (k := o) hkl.symm hn1 (star_adj.2 ⟨hl, Or.inr rfl⟩)
          (star_adj.2 ⟨Ne.symm hko, Or.inl rfl⟩),
        pay_two (k := o) hkl.symm hn2 ((hadj _ _).2 (Or.inl (star_adj.2 ⟨hl, Or.inr rfl⟩)))
          ((hadj _ _).2 (Or.inl (star_adj.2 ⟨Ne.symm hko, Or.inl rfl⟩)))]
  rw [this]
  ring

/-- **Stability of the star** (JW Proposition 2): the star is pairwise stable
when `δ − δ² ≤ c ≤ δ`. -/
theorem star_stable {δ c : ℝ} (h1 : δ - δ ^ 2 ≤ c) (h2 : c ≤ δ) (o : Fin n) :
    IsPairwiseStable (star o) δ c := by
  refine ⟨fun i j hij => ?_, fun i j hij hn hgain => ?_⟩
  · rcases (star_adj.1 hij).2 with rfl | rfl
    · rw [utility_cutStar_center (star_adj.1 hij).1.symm, utility_star_center]
      nlinarith
    · rw [Sym2.eq_swap, utility_cutStar_leaf (star_adj.1 hij).1,
        utility_star_leaf _ _ (star_adj.1 hij).1]
      have : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have := (star_adj.1 hij).1
        have hv : i.val ≠ j.val := fun h => this (Fin.ext h)
        have : 2 ≤ n := by omega
        have : (2 : ℝ) ≤ n := by exact_mod_cast this
        linarith
      nlinarith [sq_nonneg δ]
  · have hio : i ≠ o := fun h => hn (star_adj.2 ⟨hij, Or.inl h⟩)
    have hjo : j ≠ o := fun h => hn (star_adj.2 ⟨hij, Or.inr h⟩)
    rw [utility_star_add hio hjo hij] at hgain
    linarith

/-- **Stability vs efficiency** (Jackson–Wolinsky): if `δ < c < δ + (n − 2)δ²/2`,
the empty network is pairwise stable and the star is not, yet the star has
strictly higher total value than the empty network. -/
theorem tension (hn : 3 ≤ n) {δ c : ℝ} (h1 : δ < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2)
    (o : Fin n) :
    IsPairwiseStable (⊥ : SimpleGraph (Fin n)) δ c ∧ ¬ IsPairwiseStable (star o) δ c ∧
      value (⊥ : SimpleGraph (Fin n)) δ c < value (star o) δ c := by
  refine ⟨(bot_stable_iff (by omega)).2 h1.le, star_not_stable (by omega) h1 o, ?_⟩
  rw [value_bot, value_star]
  have : (2 : ℝ) ≤ n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 0 < 2 * (δ - c) + ((n : ℝ) - 2) * δ ^ 2 := by linarith
  positivity

/-- Non-vacuity of `tension`: three agents, `δ = 1/2`, `c = 9/16`. -/
theorem tension_example :
    IsPairwiseStable (⊥ : SimpleGraph (Fin 3)) (1 / 2) (9 / 16) ∧
      ¬ IsPairwiseStable (star (0 : Fin 3)) (1 / 2) (9 / 16) ∧
      value (⊥ : SimpleGraph (Fin 3)) (1 / 2) (9 / 16) < value (star (0 : Fin 3)) (1 / 2) (9 / 16) :=
  tension (by norm_num) (by norm_num) (by norm_num) 0

/-- Non-vacuity of `star_stable`: three agents, `δ = 1/2`, `c = 1/3`. -/
theorem star_stable_example : IsPairwiseStable (star (0 : Fin 3)) (1 / 2) (1 / 3) :=
  star_stable (by norm_num) (by norm_num) 0

/-- Non-vacuity of `value_lt_top`: three agents, `δ = 1/2`, `c = 1/8`. -/
theorem top_unique_example (G : SimpleGraph (Fin 3)) (hG : G ≠ ⊤) :
    value G (1 / 2) (1 / 8) < value (⊤ : SimpleGraph (Fin 3)) (1 / 2) (1 / 8) :=
  value_lt_top (by norm_num) (by norm_num) (by norm_num) hG

end JacksonWolinsky

end Econ
