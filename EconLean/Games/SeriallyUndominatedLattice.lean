/-
# Serially undominated strategies in supermodular games on complete lattices

Milgrom and Roberts (1990), *Rationalizability, learning, and equilibrium in games with
strategic complementarities*, Econometrica, Thm. 5, in the ordinal form of Milgrom and Shannon
(1994), *Monotone comparative statics*, Econometrica, §4: on complete lattice strategy sets
with payoffs quasisupermodular in the own strategy and single crossing in (own strategy;
profile), the serially undominated strategies lie between the least and the greatest pure Nash
equilibrium, and those bounds are attained. `Games/SupermodularISD` proves a version for finite
chains (with the dominator drawn from the surviving set, `Strategic.isd`; no lemma here relates
the two elimination procedures). This file allows arbitrary complete lattices, with the existence
of greatest and least best responses (`HasGreatestBR`, `HasLeastBR`, see `Games/NashTarski`) in
place of Milgrom–Roberts's order upper semicontinuity in the own strategy. Their order
continuity in the others' strategies, which makes finitely many rounds suffice, is not assumed.

Dominance follows Milgrom–Roberts: `a` is strictly dominated relative to sets `R` if some
strategy `b` of the *whole* strategy set does strictly better against every profile drawn from
`R`. `undomStep u R` collects the strategies not so dominated (Milgrom–Roberts's `U(R)`).

* `serialUndom u n`: the strategies surviving `n` rounds, starting from all strategies.
  `serialUndom_le_iterate`, `iterate_le_serialUndom`: strategies surviving `k` rounds lie
  between the `k`-th iterates of the least and the greatest best-response maps from the bottom
  and the top profile (the key step `lt_ownPayoff_inf_of_not_le`: a strategy not below the
  greatest best response `b` to an upper bound of the surviving profiles is strictly dominated
  by its meet with `b`).
* `SeriallyUndominated u i a`: `a` lies in some set family `R` with `R ⊆ U(R)` (the greatest
  post-fixed point of `U`; remark, not proved here: it is the limit of the possibly transfinite
  iteration of `U`). `SeriallyUndominated.mem_serialUndom`: these strategies survive every finite
  round. In infinite games they can be fewer than the survivors of all finite rounds;
  `seriallyUndominated_iff_forall_mem_serialUndom`: in finite games the two coincide.
* `seriallyUndominated_le_greatest_nash` (**Milgrom–Roberts Thm. 5**, for the post-fixed-point
  notion) and its dual: every serially undominated strategy lies between the least and the
  greatest pure equilibrium (which exist by `exists_greatest_nash`, `exists_least_nash`). On
  infinite lattices this is weaker than Milgrom–Roberts's bound on the strategies surviving all
  finite rounds, which needs their order continuity.
  `isGreatest_seriallyUndominated`, `isLeast_seriallyUndominated`: the bounds are attained, since
  point-rationalizable strategies, in particular equilibrium strategies, are serially undominated
  (`PointRationalizable.seriallyUndominated`).
* `exists_serialUndom_extremal` (finite lattices): after finitely many rounds the least and the
  greatest surviving strategies are the least and greatest equilibrium strategies;
  `exists_serialUndom_eq_of_unique`: a unique pure equilibrium is dominance solvable.
* Witness `rpGame` (from `Games/PointRationalizable`, a finite chain): action `3` is strictly
  dominated at once, action `2` survives the first round (it is a best response to `3`) but not
  the second. There the serially undominated and point-rationalizable actions coincide (`0`, `1`).

Not formalized: dominance by mixed strategies on infinite lattices (finite chains are in
`Games/SupermodularRationalizable`), and Milgrom–Roberts's order-continuity conditions under
which the finite rounds already reach the extremal equilibria in infinite games; a witness on a
non-chain or infinite lattice.
-/
module

public import EconLean.Games.PointRationalizable
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Econ

open Function

variable {I : Type*} [DecidableEq I] {S : I → Type*}

/-- `a` is **not strictly dominated** for `i` relative to the sets `R` (Milgrom–Roberts 1990):
no strategy `b` does strictly better than `a` against every profile drawn from `R`. -/
def UndominatedIn (u : I → (∀ j, S j) → ℝ) (R : ∀ j, Set (S j)) (i : I) (a : S i) : Prop :=
  ¬ ∃ b : S i, ∀ s : ∀ j, S j, (∀ j, s j ∈ R j) → ownPayoff u i a s < ownPayoff u i b s

/-- One round of deletion (Milgrom–Roberts's `U(R)`): the strategies not strictly dominated
relative to `R`. -/
def undomStep (u : I → (∀ j, S j) → ℝ) (R : ∀ j, Set (S j)) : ∀ j, Set (S j) :=
  fun i => {a | UndominatedIn u R i a}

/-- `U` is monotone: against more profiles, fewer strategies are dominated. -/
theorem undomStep_mono {u : I → (∀ j, S j) → ℝ} {R R' : ∀ j, Set (S j)}
    (h : ∀ j, R j ⊆ R' j) (i : I) : undomStep u R i ⊆ undomStep u R' i :=
  fun _ ha ⟨b, hb⟩ => ha ⟨b, fun s hs => hb s fun j => h j (hs j)⟩

/-- Strategies surviving `n` rounds of iterated strict dominance, starting from all. -/
def serialUndom (u : I → (∀ j, S j) → ℝ) : ℕ → ∀ j, Set (S j)
  | 0 => fun _ => Set.univ
  | n + 1 => undomStep u (serialUndom u n)

/-- Surviving sets shrink. -/
theorem serialUndom_succ_subset (u : I → (∀ j, S j) → ℝ) (n : ℕ) (i : I) :
    serialUndom u (n + 1) i ⊆ serialUndom u n i := by
  induction n generalizing i with
  | zero => exact Set.subset_univ _
  | succ n ih => exact undomStep_mono ih i

/-- **Serially undominated strategy**: it lies in a family `R` of strategy sets with
`R ⊆ U(R)`, i.e. no strategy in `R` is strictly dominated relative to `R`. -/
def SeriallyUndominated (u : I → (∀ j, S j) → ℝ) (i : I) (a : S i) : Prop :=
  ∃ R : ∀ j, Set (S j), (∀ j, R j ⊆ undomStep u R j) ∧ a ∈ R i

/-- Serially undominated strategies survive every finite round. -/
theorem SeriallyUndominated.mem_serialUndom {u : I → (∀ j, S j) → ℝ} {i : I} {a : S i}
    (h : SeriallyUndominated u i a) (n : ℕ) : a ∈ serialUndom u n i := by
  obtain ⟨R, hR, ha⟩ := h
  have key : ∀ n j, R j ⊆ serialUndom u n j := by
    intro n
    induction n with
    | zero => exact fun _ => Set.subset_univ _
    | succ n ih => exact fun j => (hR j).trans (undomStep_mono ih j)
  exact key n i ha

/-- A best response to a profile drawn from `R` is not strictly dominated relative to `R`. -/
theorem undominatedIn_of_bestResponse {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)} {i : I}
    {s : ∀ j, S j} (hs : ∀ j, s j ∈ R j) {a : S i} (ha : IsBestResponse u i s a) :
    UndominatedIn u R i a :=
  fun ⟨b, hb⟩ => absurd (ha b) (not_le.2 (hb s hs))

/-- Point-rationalizable strategies are serially undominated. -/
theorem PointRationalizable.seriallyUndominated {u : I → (∀ j, S j) → ℝ} {i : I} {a : S i}
    (h : PointRationalizable u i a) : SeriallyUndominated u i a := by
  obtain ⟨R, hR, ha⟩ := h
  refine ⟨R, fun j b hb => ?_, ha⟩
  obtain ⟨s, hs, hbs⟩ := hR j b hb
  exact undominatedIn_of_bestResponse hs hbs

/-- Equilibrium strategies are serially undominated. -/
theorem seriallyUndominated_of_nash {u : I → (∀ j, S j) → ℝ} {x : ∀ j, S j} (hx : IsNash u x)
    (i : I) : SeriallyUndominated u i (x i) :=
  (pointRationalizable_of_nash hx i).seriallyUndominated

/-- Milgrom–Roberts's operator `U` as a monotone map on families of strategy sets. -/
def undomStepHom (u : I → (∀ j, S j) → ℝ) : (∀ j, Set (S j)) →o (∀ j, Set (S j)) where
  toFun := undomStep u
  monotone' _ _ h := undomStep_mono h

theorem serialUndom_eq_iterate (u : I → (∀ j, S j) → ℝ) (n : ℕ) :
    serialUndom u n = (undomStepHom u)^[n] ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ← ih]; rfl

variable [∀ i, CompleteLattice (S i)]

/-- **Key step** (Milgrom–Roberts 1990, proof of Thm. 5): if `a` is not below the greatest best
response `b` to `x`, then against every profile `z ≤ x` the meet `a ⊓ b` does strictly better
than `a`. -/
theorem lt_ownPayoff_inf_of_not_le {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x : ∀ j, S j} {i : I} {a : S i}
    (ha : ¬ a ≤ greatestBRMap hq hs hg x i) {z : ∀ j, S j} (hz : z ≤ x) :
    ownPayoff u i a z < ownPayoff u i (a ⊓ greatestBRMap hq hs hg x i) z := by
  set b := greatestBRMap hq hs hg x i with hbdef
  have hb : IsBestResponse u i x b := hg i x
  have h1 : ownPayoff u i (a ⊔ b) x < ownPayoff u i b x := by
    by_contra h
    push Not at h
    have hbr : IsBestResponse u i x (a ⊔ b) := fun t => (hb t).trans h
    exact ha (le_sup_left.trans (le_sSup hbr : a ⊔ b ≤ b))
  have h2 : ownPayoff u i (a ⊔ b) z < ownPayoff u i b z := by
    by_contra h
    push Not at h
    exact absurd ((hs i b (a ⊔ b) le_sup_right z x hz).1 h) (not_le.2 h1)
  by_contra h
  push Not at h
  exact absurd ((hq i a b z).1 h) (not_le.2 h2)

/-- Dually, if `a` is not above the least best response `b` to `x`, then against every profile
`z ≥ x` the join `a ⊔ b` does strictly better than `a`. -/
theorem lt_ownPayoff_sup_of_not_le {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} {i : I} {a : S i}
    (ha : ¬ leastBRMap hq hs hl x i ≤ a) {z : ∀ j, S j} (hz : x ≤ z) :
    ownPayoff u i a z < ownPayoff u i (a ⊔ leastBRMap hq hs hl x i) z := by
  set b := leastBRMap hq hs hl x i with hbdef
  have hb : IsBestResponse u i x b := hl i x
  have h1 : ownPayoff u i (a ⊓ b) x < ownPayoff u i b x := by
    by_contra h
    push Not at h
    have hbr : IsBestResponse u i x (a ⊓ b) := fun t => (hb t).trans h
    exact ha ((sInf_le hbr : b ≤ a ⊓ b).trans inf_le_left)
  have h2 : ownPayoff u i (a ⊓ b) z < ownPayoff u i b z :=
    (hs i (a ⊓ b) b inf_le_right x z hz).2 h1
  have h3 := (hq i b a z).2 (by rwa [inf_comm])
  rwa [sup_comm] at h3

/-- If every profile drawn from `R` lies below `x`, a strategy undominated relative to `R` lies
below the greatest best response to `x`. -/
theorem le_greatestBRMap_of_mem_undomStep {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {R : ∀ j, Set (S j)} {x : ∀ j, S j}
    (hRx : ∀ s : ∀ j, S j, (∀ j, s j ∈ R j) → s ≤ x) {i : I} {a : S i}
    (ha : a ∈ undomStep u R i) : a ≤ greatestBRMap hq hs hg x i := by
  by_contra h
  exact ha ⟨_, fun s hs' => lt_ownPayoff_inf_of_not_le hq hs hg h (hRx s hs')⟩

/-- Dually, above the least best response. -/
theorem leastBRMap_le_of_mem_undomStep {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {R : ∀ j, Set (S j)} {x : ∀ j, S j}
    (hRx : ∀ s : ∀ j, S j, (∀ j, s j ∈ R j) → x ≤ s) {i : I} {a : S i}
    (ha : a ∈ undomStep u R i) : leastBRMap hq hs hl x i ≤ a := by
  by_contra h
  exact ha ⟨_, fun s hs' => lt_ownPayoff_sup_of_not_le hq hs hl h (hRx s hs')⟩

/-- Strategies surviving `k` rounds lie below the `k`-th iterate of the greatest best-response
map from the top profile. -/
theorem serialUndom_le_iterate {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) (k : ℕ) (i : I) :
    ∀ a ∈ serialUndom u k i, a ≤ ((greatestBRMap hq hs hg)^[k] ⊤) i := by
  induction k generalizing i with
  | zero => exact fun a _ => le_top
  | succ k ih =>
    intro a ha
    rw [iterate_succ_apply']
    exact le_greatestBRMap_of_mem_undomStep hq hs hg (fun s hs' j => ih j _ (hs' j)) ha

/-- Dually, strategies surviving `k` rounds lie above the `k`-th iterate of the least
best-response map from the bottom profile. -/
theorem iterate_le_serialUndom {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) (k : ℕ) (i : I) :
    ∀ a ∈ serialUndom u k i, ((leastBRMap hq hs hl)^[k] ⊥) i ≤ a := by
  induction k generalizing i with
  | zero => exact fun a _ => bot_le
  | succ k ih =>
    intro a ha
    rw [iterate_succ_apply']
    exact leastBRMap_le_of_mem_undomStep hq hs hl (fun s hs' j => ih j _ (hs' j)) ha

/-- A fixed point of the greatest best-response map is a Nash equilibrium. -/
theorem isNash_of_greatestBRMap_eq {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x : ∀ j, S j} (hx : greatestBRMap hq hs hg x = x) : IsNash u x :=
  (isNash_iff_bestResponse u x).2 fun i => by
    have e : sSup {a | IsBestResponse u i x a} = x i := congrFun hx i
    exact e ▸ hg i x

/-- A fixed point of the least best-response map is a Nash equilibrium. -/
theorem isNash_of_leastBRMap_eq {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hx : leastBRMap hq hs hl x = x) : IsNash u x :=
  (isNash_iff_bestResponse u x).2 fun i => by
    have e : sInf {a | IsBestResponse u i x a} = x i := congrFun hx i
    exact e ▸ hl i x

/-- **Milgrom–Roberts upper bound** (1990, Thm. 5; Milgrom–Shannon 1994, §4): under the
Milgrom–Shannon conditions with greatest best responses, every serially undominated strategy
(in the post-fixed-point sense of `SeriallyUndominated`) lies below the corresponding component
of the greatest pure equilibrium `x'`. -/
theorem seriallyUndominated_le_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hgr : ∀ y, IsNash u y → y ≤ x') {i : I} {a : S i}
    (ha : SeriallyUndominated u i a) : a ≤ x' i := by
  obtain ⟨R, hR, haR⟩ := ha
  set G := greatestBRMap hq hs hg
  set xb : ∀ j, S j := fun j => sSup (R j)
  have hxG : xb ≤ G xb := fun j => sSup_le fun b hb =>
    le_greatestBRMap_of_mem_undomStep hq hs hg (fun s hs' k => le_sSup (hs' k)) (hR j hb)
  have hgfp : IsNash u G.gfp := isNash_of_greatestBRMap_eq hq hs hg G.map_gfp
  exact (le_sSup haR).trans ((G.le_gfp hxG).trans (hgr _ hgfp) i)

/-- **Milgrom–Roberts lower bound**: every serially undominated strategy lies above the
corresponding component of the least pure equilibrium `x`. -/
theorem least_nash_le_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hle : ∀ y, IsNash u y → x ≤ y) {i : I} {a : S i}
    (ha : SeriallyUndominated u i a) : x i ≤ a := by
  obtain ⟨R, hR, haR⟩ := ha
  set L := leastBRMap hq hs hl
  set xb : ∀ j, S j := fun j => sInf (R j)
  have hxL : L xb ≤ xb := fun j => le_sInf fun b hb =>
    leastBRMap_le_of_mem_undomStep hq hs hl (fun s hs' k => sInf_le (hs' k)) (hR j hb)
  have hlfp : IsNash u L.lfp := isNash_of_leastBRMap_eq hq hs hl L.map_lfp
  exact ((hle _ hlfp) i).trans ((L.lfp_le hxL i).trans (sInf_le haR))

/-- The greatest serially undominated strategy of each player is her strategy in the greatest
pure equilibrium. -/
theorem isGreatest_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hx' : IsNash u x') (hgr : ∀ y, IsNash u y → y ≤ x')
    (i : I) : IsGreatest {a | SeriallyUndominated u i a} (x' i) :=
  ⟨seriallyUndominated_of_nash hx' i, fun _ ha =>
    seriallyUndominated_le_greatest_nash hq hs hg hgr ha⟩

/-- The least serially undominated strategy of each player is her strategy in the least pure
equilibrium. -/
theorem isLeast_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hx : IsNash u x) (hle : ∀ y, IsNash u y → x ≤ y)
    (i : I) : IsLeast {a | SeriallyUndominated u i a} (x i) :=
  ⟨seriallyUndominated_of_nash hx i, fun _ ha =>
    least_nash_le_seriallyUndominated hq hs hl hle ha⟩

/-- With a unique pure equilibrium `x`, its strategies are the only serially undominated ones:
the game is dominance solvable in Milgrom–Roberts's sense. -/
theorem seriallyUndominated_iff_of_unique {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) (hl : HasLeastBR u) {x : ∀ j, S j} (hx : IsNash u x)
    (huniq : ∀ y, IsNash u y → y = x) (i : I) (a : S i) :
    SeriallyUndominated u i a ↔ a = x i :=
  ⟨fun ha => le_antisymm
      (seriallyUndominated_le_greatest_nash hq hs hg (fun y hy => (huniq y hy).le) ha)
      (least_nash_le_seriallyUndominated hq hs hl (fun y hy => (huniq y hy).ge) ha),
    fun h => h ▸ seriallyUndominated_of_nash hx i⟩

/-- On a finite type, the iterates of a monotone map from the top reach a fixed point. -/
theorem exists_iterate_top_fixed {α : Type*} [CompleteLattice α] [Finite α] (f : α →o α) :
    ∃ n, f (f^[n] ⊤) = f^[n] ⊤ := by
  have hanti : Antitone fun n => f^[n] ⊤ := f.monotone.antitone_iterate_of_map_le le_top
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] ⊤
  have key : ∀ m n, m < n → f^[m] ⊤ = f^[n] ⊤ → f (f^[m] ⊤) = f^[m] ⊤ := by
    intro m n hmn he
    rw [← iterate_succ_apply' f m]
    exact le_antisymm (hanti (Nat.le_succ m)) (he ▸ hanti hmn)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨m, key m n h he⟩
  · exact ⟨n, key n m h he.symm⟩

/-- On a finite type, the iterates of a monotone map from the bottom reach a fixed point. -/
theorem exists_iterate_bot_fixed {α : Type*} [CompleteLattice α] [Finite α] (f : α →o α) :
    ∃ n, f (f^[n] ⊥) = f^[n] ⊥ :=
  exists_iterate_top_fixed (α := αᵒᵈ) f.dual

omit [∀ i, CompleteLattice (S i)] in
/-- In finite games the two notions agree: a strategy is serially undominated (lies in some
`R ⊆ U(R)`) iff it survives every finite round, since the rounds stabilize. -/
theorem seriallyUndominated_iff_forall_mem_serialUndom [Finite I] [∀ i, Finite (S i)]
    {u : I → (∀ j, S j) → ℝ} {i : I} {a : S i} :
    SeriallyUndominated u i a ↔ ∀ n, a ∈ serialUndom u n i := by
  refine ⟨fun h n => h.mem_serialUndom n, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_iterate_top_fixed (undomStepHom u)
  refine ⟨serialUndom u n, fun j => ?_, h n⟩
  rw [serialUndom_eq_iterate]
  exact (congrFun hn j).ge

/-- **Finite lattice games** (the finite-game form of Milgrom–Roberts 1990, Thm. 5): after
finitely many rounds of iterated strict dominance, and at every later round, each player's
greatest and least surviving strategies are her strategies in the greatest and the least pure
equilibrium. -/
theorem exists_serialUndom_extremal [Finite I] [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    {x' x : ∀ j, S j} (hx' : IsNash u x') (hgr : ∀ y, IsNash u y → y ≤ x') (hx : IsNash u x)
    (hle : ∀ y, IsNash u y → x ≤ y) :
    ∃ n, ∀ m ≥ n, ∀ i, IsGreatest (serialUndom u m i) (x' i) ∧
      IsLeast (serialUndom u m i) (x i) := by
  have hg := hasGreatestBR_of_finite hq
  have hl := hasLeastBR_of_finite hq
  set G := greatestBRMap hq hs hg
  set L := leastBRMap hq hs hl
  obtain ⟨n₁, h₁⟩ := exists_iterate_top_fixed G
  obtain ⟨n₂, h₂⟩ := exists_iterate_bot_fixed L
  refine ⟨max n₁ n₂, fun m hm i => ⟨⟨(seriallyUndominated_of_nash hx' i).mem_serialUndom m,
    fun a ha => ?_⟩, ⟨(seriallyUndominated_of_nash hx i).mem_serialUndom m, fun a ha => ?_⟩⟩⟩
  · have e : G^[m] ⊤ = G^[n₁] ⊤ := by
      rw [← Nat.sub_add_cancel (le_of_max_le_left hm), iterate_add_apply, iterate_fixed h₁]
    have hb := serialUndom_le_iterate hq hs hg m i a ha
    rw [e] at hb
    exact hb.trans (hgr _ (isNash_of_greatestBRMap_eq hq hs hg h₁) i)
  · have e : L^[m] ⊥ = L^[n₂] ⊥ := by
      rw [← Nat.sub_add_cancel (le_of_max_le_right hm), iterate_add_apply, iterate_fixed h₂]
    have hb := iterate_le_serialUndom hq hs hl m i a ha
    rw [e] at hb
    exact (hle _ (isNash_of_leastBRMap_eq hq hs hl h₂) i).trans hb

/-- **Dominance solvability** on finite lattices: if every pure equilibrium equals `x` (one exists
there, so `x` is the unique equilibrium), after finitely many rounds exactly `x` survives. -/
theorem exists_serialUndom_eq_of_unique [Finite I] [∀ i, Finite (S i)]
    {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    {x : ∀ j, S j} (huniq : ∀ y, IsNash u y → y = x) :
    ∃ n, ∀ m ≥ n, ∀ i, serialUndom u m i = {x i} := by
  obtain ⟨⟨y, hy, -⟩, -⟩ := exists_greatest_least_nash_finite hq hs
  have hx : IsNash u x := huniq y hy ▸ hy
  obtain ⟨n, hn⟩ := exists_serialUndom_extremal hq hs hx (fun y hy => (huniq y hy).le) hx
    (fun y hy => (huniq y hy).ge)
  refine ⟨n, fun m hm i => Set.eq_singleton_iff_unique_mem.2 ⟨(hn m hm i).1.1, fun a ha => ?_⟩⟩
  exact le_antisymm ((hn m hm i).1.2 ha) ((hn m hm i).2.2 ha)

/-! ### Witness: elimination takes more than one round -/

/-- In `rpGame`, action `3` is strictly dominated (by `2`) in the first round. -/
theorem rpGame_three_not_mem_serialUndom_one (i : Fin 2) : (3 : Fin 4) ∉ serialUndom rpGame 1 i :=
  have key : ∀ p : Fin 4, rpTbl 3 p < rpTbl 2 p := by decide
  fun h => h ⟨2, fun s _ => by rw [rpGame_own, rpGame_own, Int.cast_lt]; exact key _⟩

/-- In `rpGame`, action `2` survives the first round (it is a best response to `3`), but is
eliminated in the second (once `3` is gone, `1` beats it) and is not serially undominated: the
serially undominated actions are `0` and `1`, the strategies of the equilibria `(0, 0)` and
`(1, 1)`. -/
theorem rpGame_two_eliminated :
    (∀ i, (2 : Fin 4) ∈ serialUndom rpGame 1 i) ∧ (∀ i, (2 : Fin 4) ∉ serialUndom rpGame 2 i) ∧
      ∀ i (a : Fin 4), SeriallyUndominated rpGame i a ↔ a ≤ 1 := by
  have hnash := rpGame_isNash_iff
  have h11 : IsNash rpGame ![1, 1] := (hnash _).2 (Or.inr rfl)
  have h00 : IsNash rpGame ![0, 0] := (hnash _).2 (Or.inl rfl)
  have hgr : ∀ y, IsNash rpGame y → y ≤ ![1, 1] := fun y hy => by
    rcases (hnash y).1 hy with rfl | rfl <;> decide
  have hle : ∀ y, IsNash rpGame y → ![0, 0] ≤ y := fun y hy => by
    rcases (hnash y).1 hy with rfl | rfl <;> decide
  obtain ⟨hq, hs⟩ := rpGame_conditions
  refine ⟨fun i => undominatedIn_of_bestResponse (R := fun _ => Set.univ) (s := fun _ => 3)
    (fun _ => trivial) (rpGame_two_bestResponse_not_pointRationalizable i).1, ?_, ?_⟩
  · have key : ∀ p : Fin 4, p ≠ 3 → rpTbl 2 p < rpTbl 1 p := by decide
    intro i h
    refine h ⟨1, fun s hs' => ?_⟩
    rw [rpGame_own, rpGame_own, Int.cast_lt]
    refine key _ fun h3 => rpGame_three_not_mem_serialUndom_one (1 - i) ?_
    rw [← h3]
    exact hs' (1 - i)
  · intro i a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · have := seriallyUndominated_le_greatest_nash hq hs (hasGreatestBR_of_finite hq) hgr ha
      revert this
      fin_cases i <;> simp
    · have h1 := seriallyUndominated_of_nash h11 i
      have h0 := seriallyUndominated_of_nash h00 i
      have : a = 0 ∨ a = 1 := by revert a; decide
      rcases this with rfl | rfl <;> fin_cases i <;> assumption

end Econ
