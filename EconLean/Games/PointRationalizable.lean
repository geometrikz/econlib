/-
# Point-rationalizable strategies lie between the extremal equilibria

A special case of Milgrom and Roberts (1990), *Rationalizability, learning, and equilibrium in
games with strategic complementarities*, Econometrica, Thm. 5, and of Milgrom–Shannon (1994),
Thm. 12, both stated for serially undominated strategies, a larger set: point-rationalizable ⊆
rationalizable ⊆ serially undominated, so the result here is implied by theirs, not conversely.
Point-rationalizability: Bernheim (1984), here as membership in a best-response-closed set
(this agrees with Bernheim's iterative definition under his compactness and continuity
assumptions).
`HasGreatestBR`/`HasLeastBR` replace the topological assumptions (see `Games/NashTarski.lean`).
Setting of `Games/NashTarski.lean`: complete lattice strategy sets, payoffs quasisupermodular in
the own strategy with single crossing in (own strategy; profile).

* `IsPointBRSet u R`: every strategy in `R i` is a best response to some pure profile drawn from
  the sets `R j` (Bernheim's point-rationalizability: beliefs are point beliefs).
  `PointRationalizable u i a`: `a` lies in some such set.
* `pointRationalizable_le_greatest_nash` (**Milgrom–Roberts bound**): every point-rationalizable
  strategy lies below the greatest pure equilibrium; dually
  `least_nash_le_pointRationalizable`. The proof: the componentwise supremum `x̄` of a
  best-response set satisfies `x̄ ≤ b̄(x̄)` for the greatest-best-response map `b̄`, so `x̄` lies
  below its greatest fixed point.
* `pointRationalizable_of_nash`: equilibrium strategies are point-rationalizable, so the bounds
  are attained: the greatest (least) point-rationalizable strategy of each player is
  that player's component of the greatest (least) equilibrium (`isGreatest_pointRationalizable`,
  `isLeast_pointRationalizable`).
* `pointRationalizable_eq_of_unique`: with a unique pure equilibrium, it is the only
  point-rationalizable profile.
* `rpGame_two_bestResponse_not_pointRationalizable`: a two-player game on `Fin 4` with
  equilibria `(0, 0)` and `(1, 1)` where the action `2` is a best response (to `3`) but is not
  point-rationalizable, as the bound shows.

Milgrom–Roberts's statement for strategies surviving iterated strict dominance is in
`Games/SupermodularISD` and `Games/SupermodularRationalizable` (finite chains) and
`Games/SeriallyUndominatedLattice` (complete lattices).
-/
module

public import EconLean.Games.NashTarski
public import Mathlib.Data.Fintype.Order

@[expose] public section

namespace Econ

open Function

variable {I : Type*} [DecidableEq I] {S : I → Type*}

/-- A **point best-response set**: every strategy in `R i` is a best response to some pure
profile of strategies drawn from the sets `R j`. -/
def IsPointBRSet (u : I → (∀ j, S j) → ℝ) (R : ∀ j, Set (S j)) : Prop :=
  ∀ i, ∀ a ∈ R i, ∃ s : ∀ j, S j, (∀ j, s j ∈ R j) ∧ IsBestResponse u i s a

/-- **Point-rationalizable strategy** (Bernheim 1984): it lies in some point best-response set. -/
def PointRationalizable (u : I → (∀ j, S j) → ℝ) (i : I) (a : S i) : Prop :=
  ∃ R, IsPointBRSet u R ∧ a ∈ R i

/-- Equilibrium strategies are point-rationalizable (the singletons of an equilibrium form a
point best-response set). -/
theorem pointRationalizable_of_nash {u : I → (∀ j, S j) → ℝ} {x : ∀ j, S j}
    (hx : IsNash u x) (i : I) : PointRationalizable u i (x i) :=
  ⟨fun j => {x j}, fun j a ha => ⟨x, fun _ => rfl, by
    rw [Set.mem_singleton_iff.1 ha]; exact (isNash_iff_bestResponse u x).1 hx j⟩, rfl⟩

variable [∀ i, CompleteLattice (S i)]

/-- **Milgrom–Roberts upper bound** (special case of 1990, Thm. 5, which is stated for serially
undominated strategies) for point-rationalizability: under the
Milgrom–Shannon conditions with greatest best responses, every point-rationalizable strategy
lies below the corresponding component of the greatest pure equilibrium `x'`. -/
theorem pointRationalizable_le_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hgr : ∀ y, IsNash u y → y ≤ x') {i : I} {a : S i}
    (ha : PointRationalizable u i a) : a ≤ x' i := by
  obtain ⟨R, hR, haR⟩ := ha
  set G := greatestBRMap hq hs hg
  set xb : ∀ j, S j := fun j => sSup (R j)
  have hxG : xb ≤ G xb := fun j => sSup_le fun b hb => by
    obtain ⟨s, hsR, hbs⟩ := hR j b hb
    have hsx : s ≤ xb := fun k => le_sSup (hsR k)
    exact le_sup_left.trans (le_sSup (bestResponse_inf_sup (hq j) (hs j) hsx hbs (hg j xb)).2)
  have hnash : IsNash u G.gfp := (isNash_iff_bestResponse u _).2 fun j => by
    have e : sSup {b | IsBestResponse u j G.gfp b} = G.gfp j := congrFun G.map_gfp j
    exact e ▸ hg j G.gfp
  exact (le_sSup haR).trans (((G.le_gfp hxG).trans (hgr _ hnash)) i)

/-- **Milgrom–Roberts lower bound**, dually: every point-rationalizable strategy lies above the
corresponding component of the least pure equilibrium `x`. -/
theorem least_nash_le_pointRationalizable {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hle : ∀ y, IsNash u y → x ≤ y) {i : I} {a : S i}
    (ha : PointRationalizable u i a) : x i ≤ a := by
  obtain ⟨R, hR, haR⟩ := ha
  set L := leastBRMap hq hs hl
  set xb : ∀ j, S j := fun j => sInf (R j)
  have hxL : L xb ≤ xb := fun j => le_sInf fun b hb => by
    obtain ⟨s, hsR, hbs⟩ := hR j b hb
    have hsx : xb ≤ s := fun k => sInf_le (hsR k)
    exact (sInf_le (bestResponse_inf_sup (hq j) (hs j) hsx (hl j xb) hbs).1).trans inf_le_right
  have hnash : IsNash u L.lfp := (isNash_iff_bestResponse u _).2 fun j => by
    have e : sInf {b | IsBestResponse u j L.lfp b} = L.lfp j := congrFun L.map_lfp j
    exact e ▸ hl j L.lfp
  exact ((hle _ hnash).trans (L.lfp_le hxL) i).trans (sInf_le haR)

/-- The greatest point-rationalizable strategy of each player is that player's component of the
greatest pure equilibrium. -/
theorem isGreatest_pointRationalizable {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hx' : IsNash u x')
    (hgr : ∀ y, IsNash u y → y ≤ x') (i : I) :
    IsGreatest {a | PointRationalizable u i a} (x' i) :=
  ⟨pointRationalizable_of_nash hx' i,
    fun _ ha => pointRationalizable_le_greatest_nash hq hs hg hgr ha⟩

/-- The least point-rationalizable strategy of each player is that player's component of the
least pure equilibrium. -/
theorem isLeast_pointRationalizable {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hx : IsNash u x)
    (hle : ∀ y, IsNash u y → x ≤ y) (i : I) :
    IsLeast {a | PointRationalizable u i a} (x i) :=
  ⟨pointRationalizable_of_nash hx i,
    fun _ ha => least_nash_le_pointRationalizable hq hs hl hle ha⟩

/-- **Unique equilibrium ⟹ unique point-rationalizable profile**: if `x` is the only pure
equilibrium, every point-rationalizable strategy of `i` equals `x i`. -/
theorem pointRationalizable_eq_of_unique {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) (hl : HasLeastBR u) {x : ∀ j, S j}
    (huniq : ∀ y, IsNash u y → y = x) {i : I} {a : S i} (ha : PointRationalizable u i a) :
    a = x i :=
  le_antisymm (pointRationalizable_le_greatest_nash hq hs hg (fun y hy => (huniq y hy).le) ha)
    (least_nash_le_pointRationalizable hq hs hl (fun y hy => (huniq y hy).ge) ha)

/-! ### Witness: a best response that is not point-rationalizable -/

/-- Target action `0, 1, 1, 2` against opponent action `0, 1, 2, 3`. -/
def rpTarget : Fin 4 → ℤ := ![0, 1, 1, 2]

/-- Integer payoff `−(a − rpTarget p)²` of action `a` against opponent action `p`. -/
def rpTbl (a p : Fin 4) : ℤ := -((a : ℤ) - rpTarget p) ^ 2

/-- Two players on `Fin 4`, each with best response `rpTarget` to the opponent's action. -/
noncomputable def rpGame : Fin 2 → (Fin 2 → Fin 4) → ℝ := fun i s => rpTbl (s i) (s (1 - i))

theorem rpGame_own (i : Fin 2) (a : Fin 4) (s : Fin 2 → Fin 4) :
    ownPayoff rpGame i a s = rpTbl a (s (1 - i)) := by
  fin_cases i <;> simp [ownPayoff, rpGame, update]

theorem rpGame_conditions :
    (∀ i, QuasiSupermodular (ownPayoff rpGame i)) ∧ ∀ i, SingleCrossingOn (ownPayoff rpGame i) := by
  refine ⟨fun i => quasiSupermodular_of_linearOrder _, fun i a a' ha s s' hs => ?_⟩
  simp only [rpGame_own, Int.cast_le, Int.cast_lt]
  have hp : s (1 - i) ≤ s' (1 - i) := hs _
  generalize s (1 - i) = p at hp
  generalize s' (1 - i) = p' at hp
  revert a a' p p'
  decide

/-- The equilibria of `rpGame` are exactly `(0, 0)` and `(1, 1)`. -/
theorem rpGame_isNash_iff (s : Fin 2 → Fin 4) :
    IsNash rpGame s ↔ s = ![0, 0] ∨ s = ![1, 1] := by
  have e : IsNash rpGame s ↔ ∀ i t, rpTbl t (s (1 - i)) ≤ rpTbl (s i) (s (1 - i)) := by
    refine forall_congr' fun i => forall_congr' fun t => ?_
    have h2 : rpGame i s = rpTbl (s i) (s (1 - i)) := rfl
    change ownPayoff rpGame i t s ≤ rpGame i s ↔ _
    rw [rpGame_own, h2, Int.cast_le]
  rw [e]
  clear e
  revert s
  decide

/-- In `rpGame` the action `2` is a best response (to the opponent playing `3`) but is not
point-rationalizable: it lies above the greatest equilibrium `(1, 1)`, so the Milgrom–Roberts
bound removes it. -/
theorem rpGame_two_bestResponse_not_pointRationalizable (i : Fin 2) :
    IsBestResponse rpGame i (fun _ => 3) 2 ∧ ¬ PointRationalizable rpGame i 2 := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · change ownPayoff rpGame i t _ ≤ ownPayoff rpGame i 2 _
    rw [rpGame_own, rpGame_own, Int.cast_le]
    revert t
    decide
  · have hgr : ∀ y, IsNash rpGame y → y ≤ ![1, 1] := fun y hy => by
      rcases (rpGame_isNash_iff y).1 hy with rfl | rfl <;> decide
    have hb := pointRationalizable_le_greatest_nash (S := fun _ : Fin 2 => Fin 4)
      rpGame_conditions.1 rpGame_conditions.2 (hasGreatestBR_of_finite rpGame_conditions.1) hgr h
    revert hb
    fin_cases i <;> decide

end Econ
