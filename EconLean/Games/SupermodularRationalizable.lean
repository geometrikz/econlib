/-
# Rationalizability and mixed dominance in supermodular games (Milgrom–Roberts 1990)

Milgrom and Roberts (1990), *Rationalizability, Learning, and Equilibrium in Games with
Strategic Complementarities*, Econometrica, Thm. 5 (stated for pure dominance) and the
discussion following it; Milgrom and Shannon (1994), §4 (ordinal form). This file completes
`Games/SupermodularISD`, which bounds the strategies surviving iterated deletion of strategies
strictly dominated by *pure* strategies (`isd`), with the two other standard solution sets of
`Games/Rationalizability`:

* `isdMixed` (deletion of strategies strictly dominated by *mixed* strategies, MWG §8.D):
  `bestResponse_mem_isdMixed`, `isNash_mem_isdMixed`, `isdMixed_le_upperIter`,
  `lowerIter_le_isdMixed`, and `isdMixed_extremal_nash`: at some round, each player's least and
  greatest surviving strategies are her strategies in the least and greatest pure equilibria
  (and so at every later round, since surviving sets shrink and equilibria survive).
* rationalizable strategies (MWG Def. 8.C.3, independent beliefs): `isNash_rationalizable`
  (pure equilibrium strategies are rationalizable) and `rationalizable_extremal_nash`: each
  player's least and greatest rationalizable strategies are her strategies in the least and
  greatest pure equilibria.
* `rationalizable_iff_of_unique_nash`, `isdMixed_eq_singleton_of_unique_nash`: with a unique
  pure equilibrium, it is the only rationalizable profile and the only survivor of mixed
  dominance; the witness `quadGame` (from `Games/SupermodularISD`) satisfies both.

Strategy sets are finite chains with (ordinal) strategic complements; Milgrom–Roberts allow
complete lattices. Rationalizability here uses MWG's independent beliefs. Rationalizability with
correlated beliefs gives a weakly larger set, which in finite games equals the `isdMixed` limit
(Pearce 1984; that identification is not formalized); since it lies between the independent
rationalizable set and `isdMixed`, its extremal elements are also the extremal equilibria.
-/
module

public import EconLean.Games.SupermodularISD
public import EconLean.Games.Rationalizability

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

omit [∀ i, LinearOrder (S i)] [∀ i, Nonempty (S i)] in
/-- Sets surviving mixed dominance shrink. -/
theorem isdMixed_antitone (u : I → (∀ j, S j) → ℝ) (i : I) :
    Antitone fun n => isdMixed u n i :=
  antitone_nat_of_succ_le fun _ _ h => h.1

omit [∀ i, LinearOrder (S i)] [∀ i, Nonempty (S i)] in
/-- A best response to a profile surviving `n` rounds of mixed dominance survives `n + 1`. -/
theorem bestResponse_mem_isdMixed {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j} {n : ℕ}
    (hs : ∀ j, s j ∈ isdMixed u n j) {i : I} {b : S i} (hb : IsBestResponse u i s b) :
    b ∈ isdMixed u (n + 1) i := by
  have key : ∀ m ≤ n, b ∈ isdMixed u (m + 1) i := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨trivial, ?_⟩
      rintro ⟨τ, hτ, -, hdom⟩
      have h := hdom s fun j => trivial
      have hle : ∑ x, τ x * u i (update s i x) ≤ ∑ x, τ x * u i (update s i b) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (hτ.1 x)
      rw [← sum_mul, hτ.2, one_mul] at hle
      linarith
    | succ m ih =>
      intro hm
      refine ⟨ih (by omega), ?_⟩
      rintro ⟨τ, hτ, -, hdom⟩
      have h := hdom s fun j => isdMixed_antitone u j (show m + 1 ≤ n by omega) (hs j)
      have hle : ∑ x, τ x * u i (update s i x) ≤ ∑ x, τ x * u i (update s i b) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (hτ.1 x)
      rw [← sum_mul, hτ.2, one_mul] at hle
      linarith
  exact key n le_rfl

omit [∀ i, LinearOrder (S i)] [∀ i, Nonempty (S i)] in
/-- Pure Nash equilibrium strategies survive every round of mixed dominance. -/
theorem isNash_mem_isdMixed {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j} (hs : IsNash u s) :
    ∀ n i, s i ∈ isdMixed u n i := by
  intro n
  induction n with
  | zero => exact fun i => trivial
  | succ n ih => exact fun i => bestResponse_mem_isdMixed ih ((isNash_iff_bestResponse u s).1 hs i)

omit [∀ i, Nonempty (S i)] in
/-- Domination by a surviving pure strategy is domination by a (degenerate) mixed one. -/
theorem strictlyDominatedMixed_of_pure {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)} {i : I}
    {t b : S i} (hb : b ∈ R i)
    (hdom : ∀ s : ∀ j, S j, (∀ j, s j ∈ R j) → u i (update s i t) < u i (update s i b)) :
    StrictlyDominatedMixed u R i t := by
  refine ⟨degenerate b, degenerate_mem b, fun x hx => ?_, fun s hs => ?_⟩
  · unfold degenerate at hx
    split_ifs at hx with h
    · exact h ▸ hb
    · exact absurd hx (lt_irrefl 0)
  · simpa [degenerate] using hdom s hs

/-- The `k`-th upper iterate survives `k` rounds of mixed dominance and bounds every
strategy surviving them. -/
theorem isdMixed_le_upperIter {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    (k : ℕ) :
    ∀ i, upperIter u k i ∈ isdMixed u k i ∧ ∀ t ∈ isdMixed u k i, t ≤ upperIter u k i := by
  induction k with
  | zero => exact fun i => ⟨trivial, fun t _ => (univ : Finset (S i)).le_max' t (mem_univ t)⟩
  | succ k ih =>
    intro i
    refine ⟨bestResponse_mem_isdMixed (fun j => (ih j).1) (greatestBR_isBR u i _),
      fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    set z := upperIter u k
    set b := greatestBR u i z
    have hz : u i (update z i t) < u i (update z i b) := by
      by_contra hle
      push Not at hle
      have hbr : IsBestResponse u i z t := fun t'' => (greatestBR_isBR u i z t'').trans hle
      exact absurd (le_greatestBR hbr) (not_le.2 hlt)
    refine ht.2 (strictlyDominatedMixed_of_pure (isdMixed_antitone u i (Nat.le_succ k)
      (bestResponse_mem_isdMixed (fun j => (ih j).1) (greatestBR_isBR u i z))) fun s hs => ?_)
    have hsz : s ≤ z := fun j => (ih j).2 _ (hs j)
    by_contra h
    push Not at h
    have := (hu i b t hlt.le s z hsz).1 h
    linarith

/-- The `k`-th lower iterate survives `k` rounds of mixed dominance and lies below every
strategy surviving them. -/
theorem lowerIter_le_isdMixed {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    (k : ℕ) :
    ∀ i, lowerIter u k i ∈ isdMixed u k i ∧ ∀ t ∈ isdMixed u k i, lowerIter u k i ≤ t := by
  induction k with
  | zero => exact fun i => ⟨trivial, fun t _ => (univ : Finset (S i)).min'_le t (mem_univ t)⟩
  | succ k ih =>
    intro i
    refine ⟨bestResponse_mem_isdMixed (fun j => (ih j).1) (leastBR_isBR u i _),
      fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    set z := lowerIter u k
    set b := leastBR u i z
    have hz : u i (update z i t) < u i (update z i b) := by
      by_contra hle
      push Not at hle
      have hbr : IsBestResponse u i z t := fun t'' => (leastBR_isBR u i z t'').trans hle
      exact absurd (leastBR_le hbr) (not_le.2 hlt)
    refine ht.2 (strictlyDominatedMixed_of_pure (isdMixed_antitone u i (Nat.le_succ k)
      (bestResponse_mem_isdMixed (fun j => (ih j).1) (leastBR_isBR u i z))) fun s hs => ?_)
    have hzs : z ≤ s := fun j => (ih j).2 _ (hs j)
    exact (hu i t b hlt.le z s hzs).2 hz

/-- **Mixed dominance: the extremal equilibria are the extremal survivors**
(Milgrom–Roberts 1990, Thm. 5 and the discussion following it): at some round `n` of iterated
deletion of strategies strictly dominated by mixed strategies, `slow i` is the least and
`shigh i` the greatest surviving strategy of `i`. -/
theorem isdMixed_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) :
    ∃ n, ∀ slow shigh : ∀ j, S j,
      (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) →
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) →
      ∀ i, IsLeast (isdMixed u n i) (slow i) ∧ IsGreatest (isdMixed u n i) (shigh i) := by
  obtain ⟨m, hm⟩ := exists_upperIter_nash hu
  obtain ⟨m', hm'⟩ := exists_lowerIter_nash hu
  refine ⟨max m m', fun slow shigh hlow hhigh i =>
    ⟨⟨isNash_mem_isdMixed hlow.1 _ i, fun t ht => ?_⟩,
      ⟨isNash_mem_isdMixed hhigh.1 _ i, fun t ht => ?_⟩⟩⟩
  · have ht' : t ∈ isdMixed u m' i := isdMixed_antitone u i (le_max_right m m') ht
    exact (hlow.2 _ hm' i).trans ((lowerIter_le_isdMixed hu m' i).2 t ht')
  · have ht' : t ∈ isdMixed u m i := isdMixed_antitone u i (le_max_left m m') ht
    exact ((isdMixed_le_upperIter hu m i).2 t ht').trans (hhigh.2 _ hm i)

omit [∀ i, Nonempty (S i)] in
/-- Strategies played in a pure Nash equilibrium are rationalizable. -/
theorem isNash_rationalizable [Fintype I] {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j}
    (hs : IsNash u s) (i : I) : Rationalizable u i (s i) :=
  rationalizable_of_isMixedNash ((isMixedNash_pureProfile_iff u s).2 hs)
    (by simp [pureProfile, degenerate])

/-- **The extremal equilibria are the extremal rationalizable strategies** (a corollary of
Milgrom–Roberts 1990, Thm. 5, noted there): each player's least and greatest rationalizable
strategies are her strategies in the least and the greatest pure Nash equilibria. -/
theorem rationalizable_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {slow shigh : ∀ j, S j}
    (hlow : IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s)
    (hhigh : IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) (i : I) :
    IsLeast {t | Rationalizable u i t} (slow i) ∧
      IsGreatest {t | Rationalizable u i t} (shigh i) := by
  obtain ⟨n, hn⟩ := isd_extremal_nash hu
  exact ⟨⟨isNash_rationalizable hlow.1 i, fun t ht => (hn slow shigh hlow hhigh i).1.2
      (Rationalizable.mem_isd ht n)⟩,
    ⟨isNash_rationalizable hhigh.1 i, fun t ht => (hn slow shigh hlow hhigh i).2.2
      (Rationalizable.mem_isd ht n)⟩⟩

/-- With a unique pure equilibrium `s`, `s i` is the only rationalizable strategy of `i`. -/
theorem rationalizable_iff_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) (i : I) {t : S i} :
    Rationalizable u i t ↔ t = s i := by
  have hl : IsNash u s ∧ ∀ y, IsNash u y → s ≤ y := ⟨hs, fun y hy => (huniq y hy).ge⟩
  have hh : IsNash u s ∧ ∀ y, IsNash u y → y ≤ s := ⟨hs, fun y hy => (huniq y hy).le⟩
  obtain ⟨h1, h2⟩ := rationalizable_extremal_nash hu hl hh i
  exact ⟨fun ht => le_antisymm (h2.2 ht) (h1.2 ht), fun ht => ht ▸ h1.1⟩

/-- With a unique pure equilibrium `s`, iterated deletion of strategies strictly dominated by
mixed strategies eventually leaves exactly `s`. -/
theorem isdMixed_eq_singleton_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) : ∃ n, ∀ i, isdMixed u n i = {s i} := by
  obtain ⟨n, hn⟩ := isdMixed_extremal_nash hu
  have hl : IsNash u s ∧ ∀ y, IsNash u y → s ≤ y := ⟨hs, fun y hy => (huniq y hy).ge⟩
  have hh : IsNash u s ∧ ∀ y, IsNash u y → y ≤ s := ⟨hs, fun y hy => (huniq y hy).le⟩
  refine ⟨n, fun i => Set.eq_singleton_iff_unique_mem.2 ⟨isNash_mem_isdMixed hs n i,
    fun t ht => le_antisymm ((hn s s hl hh i).2.2 ht) ((hn s s hl hh i).1.2 ht)⟩⟩

/-! ### Witness -/

/-- In the witness game `quadGame`, `2` is each player's only rationalizable strategy, and
mixed dominance eventually leaves only `(2, 2)`. -/
theorem quadGame_rationalizable :
    (∀ i (t : Fin 4), Rationalizable (S := fun _ : Bool => Fin 4) quadGame i t ↔ t = 2) ∧
      ∃ n, ∀ i, isdMixed (S := fun _ : Bool => Fin 4) quadGame n i = {2} := by
  have hu := hasOrdinalComplements_of_strategic quadGame_complements
  exact ⟨fun i t => rationalizable_iff_of_unique_nash hu quadGame_nash quadGame_unique i,
    isdMixed_eq_singleton_of_unique_nash hu quadGame_nash quadGame_unique⟩

end Econ
