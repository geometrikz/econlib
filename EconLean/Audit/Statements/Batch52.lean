/-
# Frozen statements: serially undominated strategies on complete lattices

Headline statements of `Games/SeriallyUndominatedLattice`, copied after the adversarial review
recorded in `Audit/REVIEW-batch52.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Games.SeriallyUndominatedLattice

@[expose] public section

namespace Econ.Audit

open Econ Function

variable {I : Type*} [DecidableEq I] {S : I → Type*}

theorem frozen_b52_pointRationalizable_seriallyUndominated {u : I → (∀ j, S j) → ℝ} {i : I}
    {a : S i} (h : PointRationalizable u i a) : SeriallyUndominated u i a :=
  h.seriallyUndominated

theorem frozen_b52_seriallyUndominated_iff_forall_mem_serialUndom [Finite I]
    [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ} {i : I} {a : S i} :
    SeriallyUndominated u i a ↔ ∀ n, a ∈ serialUndom u n i :=
  seriallyUndominated_iff_forall_mem_serialUndom

theorem frozen_b52_rpGame_three_not_mem_serialUndom_one (i : Fin 2) :
    (3 : Fin 4) ∉ serialUndom rpGame 1 i :=
  rpGame_three_not_mem_serialUndom_one i

theorem frozen_b52_rpGame_two_eliminated :
    (∀ i, (2 : Fin 4) ∈ serialUndom rpGame 1 i) ∧ (∀ i, (2 : Fin 4) ∉ serialUndom rpGame 2 i) ∧
      ∀ i (a : Fin 4), SeriallyUndominated rpGame i a ↔ a ≤ 1 :=
  rpGame_two_eliminated

variable [∀ i, CompleteLattice (S i)]

theorem frozen_b52_lt_ownPayoff_inf_of_not_le {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x : ∀ j, S j} {i : I} {a : S i}
    (ha : ¬ a ≤ greatestBRMap hq hs hg x i) {z : ∀ j, S j} (hz : z ≤ x) :
    ownPayoff u i a z < ownPayoff u i (a ⊓ greatestBRMap hq hs hg x i) z :=
  lt_ownPayoff_inf_of_not_le hq hs hg ha hz

theorem frozen_b52_serialUndom_le_iterate {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) (k : ℕ) (i : I) :
    ∀ a ∈ serialUndom u k i, a ≤ ((greatestBRMap hq hs hg)^[k] ⊤) i :=
  serialUndom_le_iterate hq hs hg k i

theorem frozen_b52_iterate_le_serialUndom {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) (k : ℕ) (i : I) :
    ∀ a ∈ serialUndom u k i, ((leastBRMap hq hs hl)^[k] ⊥) i ≤ a :=
  iterate_le_serialUndom hq hs hl k i

theorem frozen_b52_seriallyUndominated_le_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hgr : ∀ y, IsNash u y → y ≤ x') {i : I} {a : S i}
    (ha : SeriallyUndominated u i a) : a ≤ x' i :=
  seriallyUndominated_le_greatest_nash hq hs hg hgr ha

theorem frozen_b52_least_nash_le_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hle : ∀ y, IsNash u y → x ≤ y) {i : I} {a : S i}
    (ha : SeriallyUndominated u i a) : x i ≤ a :=
  least_nash_le_seriallyUndominated hq hs hl hle ha

theorem frozen_b52_isGreatest_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hx' : IsNash u x') (hgr : ∀ y, IsNash u y → y ≤ x')
    (i : I) : IsGreatest {a | SeriallyUndominated u i a} (x' i) :=
  isGreatest_seriallyUndominated hq hs hg hx' hgr i

theorem frozen_b52_isLeast_seriallyUndominated {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hx : IsNash u x) (hle : ∀ y, IsNash u y → x ≤ y)
    (i : I) : IsLeast {a | SeriallyUndominated u i a} (x i) :=
  isLeast_seriallyUndominated hq hs hl hx hle i

theorem frozen_b52_seriallyUndominated_iff_of_unique {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) (hl : HasLeastBR u) {x : ∀ j, S j} (hx : IsNash u x)
    (huniq : ∀ y, IsNash u y → y = x) (i : I) (a : S i) :
    SeriallyUndominated u i a ↔ a = x i :=
  seriallyUndominated_iff_of_unique hq hs hg hl hx huniq i a

theorem frozen_b52_exists_serialUndom_extremal [Finite I] [∀ i, Finite (S i)]
    {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    {x' x : ∀ j, S j} (hx' : IsNash u x') (hgr : ∀ y, IsNash u y → y ≤ x') (hx : IsNash u x)
    (hle : ∀ y, IsNash u y → x ≤ y) :
    ∃ n, ∀ m ≥ n, ∀ i, IsGreatest (serialUndom u m i) (x' i) ∧
      IsLeast (serialUndom u m i) (x i) :=
  exists_serialUndom_extremal hq hs hx' hgr hx hle

theorem frozen_b52_exists_serialUndom_eq_of_unique [Finite I] [∀ i, Finite (S i)]
    {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    {x : ∀ j, S j} (huniq : ∀ y, IsNash u y → y = x) :
    ∃ n, ∀ m ≥ n, ∀ i, serialUndom u m i = {x i} :=
  exists_serialUndom_eq_of_unique hq hs huniq

end Econ.Audit
