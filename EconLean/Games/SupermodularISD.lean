/-
# Dominance solvability in supermodular games (Milgrom–Roberts 1990)

Milgrom and Roberts (1990), *Rationalizability, Learning, and Equilibrium in Games with
Strategic Complementarities*, Econometrica, Thm. 5 (cardinal complements); Milgrom and Shannon
(1994), *Monotone Comparative Statics*, §4 (the ordinal, single-crossing form used here). In a
finite game with ordinal strategic complements (`HasOrdinalComplements`, implied by increasing
differences via `hasOrdinalComplements_of_strategic`), the strategies that survive iterated
deletion of strictly dominated strategies (`isd`, in `Games/Strategic`) all lie between the
least and the greatest pure Nash equilibrium, which themselves survive: they are the smallest
and largest serially undominated strategies. Hence a game with a unique pure equilibrium is
dominance solvable.

* `bestResponse_mem_isd` (any game): a best response to a profile surviving `n` rounds survives
  `n + 1` rounds.
* `upperIter`, `lowerIter`: iterates of the greatest (least) best response from the top
  (bottom) profile of the finite chains. `isd_le_upperIter`, `lowerIter_le_isd`: the `k`-th
  iterate survives `k` rounds and bounds every strategy surviving `k` rounds.
* `exists_upperIter_nash`, `exists_lowerIter_nash`: some iterate is a pure equilibrium.
* `isd_between_extremal_nash` and `isd_extremal_nash` (Milgrom–Roberts Thm. 5): at some round
  `n` (and, since surviving sets shrink and equilibria always survive, at every later one), the
  least and greatest surviving strategies of each player are exactly her strategies
  in the least and the greatest pure equilibria (which exist by `ordinal_least_nash`,
  `ordinal_greatest_nash`).
* `isd_eq_singleton_of_unique_nash`: with a unique pure equilibrium `s`, iterated strict
  dominance eventually leaves exactly `s`.

Dominance here is by pure strategies, as in Milgrom–Roberts' statement; the mixed-dominance and
rationalizability versions are in `Games/SupermodularRationalizable`. Strategy sets are finite
chains (Milgrom–Roberts allow complete lattices); their results on adaptive learning are in
`Games/AdaptiveLearning`.
-/
module

public import EconLean.Games.OrdinalSupermodular
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

omit [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- A best response to a profile that survives `n` rounds of iterated strict dominance
survives `n + 1` rounds. -/
theorem bestResponse_mem_isd {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j} {n : ℕ}
    (hs : ∀ j, s j ∈ isd u n j) {i : I} {b : S i} (hb : IsBestResponse u i s b) :
    b ∈ isd u (n + 1) i := by
  have key : ∀ m ≤ n, b ∈ isd u (m + 1) i := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨trivial, fun ⟨t', _, hdom⟩ => ?_⟩
      exact absurd (hb t') (not_le.2 (hdom s fun j => trivial))
    | succ m ih =>
      intro hm
      refine ⟨ih (by omega), fun ⟨t', _, hdom⟩ => ?_⟩
      have := hdom s fun j => isd_antitone u j (show m + 1 ≤ n by omega) (hs j)
      exact absurd (hb t') (not_le.2 this)
  exact key n le_rfl

/-- Iterates of the greatest best response, starting from the top profile. -/
noncomputable def upperIter (u : I → (∀ j, S j) → ℝ) : ℕ → ∀ j, S j
  | 0 => fun i => (univ : Finset (S i)).max' univ_nonempty
  | k + 1 => fun i => greatestBR u i (upperIter u k)

/-- Iterates of the least best response, starting from the bottom profile. -/
noncomputable def lowerIter (u : I → (∀ j, S j) → ℝ) : ℕ → ∀ j, S j
  | 0 => fun i => (univ : Finset (S i)).min' univ_nonempty
  | k + 1 => fun i => leastBR u i (lowerIter u k)

/-- **Upper bound by the iterates**: the `k`-th upper iterate survives `k` rounds, and every
strategy surviving `k` rounds lies below it. -/
theorem isd_le_upperIter {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) (k : ℕ) :
    ∀ i, upperIter u k i ∈ isd u k i ∧ ∀ t ∈ isd u k i, t ≤ upperIter u k i := by
  induction k with
  | zero => exact fun i => ⟨trivial, fun t _ => (univ : Finset (S i)).le_max' t (mem_univ t)⟩
  | succ k ih =>
    intro i
    refine ⟨bestResponse_mem_isd (fun j => (ih j).1) (greatestBR_isBR u i _), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    set z := upperIter u k
    set b := greatestBR u i z
    -- `t` is above the greatest best response to `z`, so it does strictly worse at `z`
    have hz : u i (update z i t) < u i (update z i b) := by
      by_contra hle
      push Not at hle
      have hbr : IsBestResponse u i z t := fun t'' => (greatestBR_isBR u i z t'').trans hle
      exact absurd (le_greatestBR hbr) (not_le.2 hlt)
    -- hence, by single crossing, against every surviving (lower) profile: `t` is dominated
    refine ht.2 ⟨b, isd_succ_subset u k i
      (bestResponse_mem_isd (fun j => (ih j).1) (greatestBR_isBR u i z)), fun s hs => ?_⟩
    have hsz : s ≤ z := fun j => (ih j).2 _ (hs j)
    by_contra h
    push Not at h
    have := (hu i b t hlt.le s z hsz).1 h
    linarith

/-- **Lower bound by the iterates**: the `k`-th lower iterate survives `k` rounds, and every
strategy surviving `k` rounds lies above it. -/
theorem lowerIter_le_isd {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) (k : ℕ) :
    ∀ i, lowerIter u k i ∈ isd u k i ∧ ∀ t ∈ isd u k i, lowerIter u k i ≤ t := by
  induction k with
  | zero => exact fun i => ⟨trivial, fun t _ => (univ : Finset (S i)).min'_le t (mem_univ t)⟩
  | succ k ih =>
    intro i
    refine ⟨bestResponse_mem_isd (fun j => (ih j).1) (leastBR_isBR u i _), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    set z := lowerIter u k
    set b := leastBR u i z
    have hz : u i (update z i t) < u i (update z i b) := by
      by_contra hle
      push Not at hle
      have hbr : IsBestResponse u i z t := fun t'' => (leastBR_isBR u i z t'').trans hle
      exact absurd (leastBR_le hbr) (not_le.2 hlt)
    refine ht.2 ⟨b, isd_succ_subset u k i
      (bestResponse_mem_isd (fun j => (ih j).1) (leastBR_isBR u i z)), fun s hs => ?_⟩
    have hzs : z ≤ s := fun j => (ih j).2 _ (hs j)
    exact (hu i t b hlt.le z s hzs).2 hz

/-- Some upper iterate is a pure Nash equilibrium. -/
theorem exists_upperIter_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) : ∃ m, IsNash u (upperIter u m) := by
  have hanti : Antitone (upperIter u) := antitone_nat_of_succ_le fun n => by
    induction n with
    | zero => exact fun i => (univ : Finset (S i)).le_max' _ (mem_univ _)
    | succ n ih => exact fun i => greatestBR_mono_ord hu i ih
  obtain ⟨m, n, he, hmn⟩ := by
    have := not_injective_infinite_finite (upperIter u)
    simpa only [Injective, not_forall, exists_prop] using this
  wlog h : m < n generalizing m n
  · exact this n m he.symm (Ne.symm hmn) (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hmn))
  have hstep : upperIter u (m + 1) = upperIter u m :=
    le_antisymm (hanti (Nat.le_succ m)) (he ▸ hanti (show m + 1 ≤ n by omega))
  exact ⟨m, isNash_of_greatestBR_fixed hstep⟩

/-- Some lower iterate is a pure Nash equilibrium. -/
theorem exists_lowerIter_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) : ∃ m, IsNash u (lowerIter u m) := by
  have hmono : Monotone (lowerIter u) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact fun i => (univ : Finset (S i)).min'_le _ (mem_univ _)
    | succ n ih => exact fun i => leastBR_mono_ord hu i ih
  obtain ⟨m, n, he, hmn⟩ := by
    have := not_injective_infinite_finite (lowerIter u)
    simpa only [Injective, not_forall, exists_prop] using this
  wlog h : m < n generalizing m n
  · exact this n m he.symm (Ne.symm hmn) (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hmn))
  have hstep : lowerIter u (m + 1) = lowerIter u m :=
    le_antisymm (he ▸ hmono (show m + 1 ≤ n by omega)) (hmono (Nat.le_succ m))
  exact ⟨m, isNash_of_leastBR_fixed hstep⟩

/-- **Iterated strict dominance is bounded by the extremal equilibria** (Milgrom–Roberts 1990,
Thm. 5): at some round `n`, every surviving strategy of every player lies between her
strategies in the least and in the greatest pure Nash equilibrium. -/
theorem isd_between_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) :
    ∃ n, ∀ slow shigh : ∀ j, S j,
      (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) →
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) →
      ∀ i, ∀ t ∈ isd u n i, slow i ≤ t ∧ t ≤ shigh i := by
  obtain ⟨m, hm⟩ := exists_upperIter_nash hu
  obtain ⟨m', hm'⟩ := exists_lowerIter_nash hu
  refine ⟨max m m', fun slow shigh hlow hhigh i t ht => ⟨?_, ?_⟩⟩
  · have ht' : t ∈ isd u m' i := isd_antitone u i (le_max_right m m') ht
    exact (hlow.2 _ hm' i).trans ((lowerIter_le_isd hu m' i).2 t ht')
  · have ht' : t ∈ isd u m i := isd_antitone u i (le_max_left m m') ht
    exact ((isd_le_upperIter hu m i).2 t ht').trans (hhigh.2 _ hm i)

/-- **The extremal equilibria are the extremal serially undominated strategies**
(Milgrom–Roberts 1990, Thm. 5): at some round `n`, `slow i` is the least and `shigh i` the
greatest strategy of `i` surviving `n` rounds of iterated strict dominance. -/
theorem isd_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) :
    ∃ n, ∀ slow shigh : ∀ j, S j,
      (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) →
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) →
      ∀ i, IsLeast (isd u n i) (slow i) ∧ IsGreatest (isd u n i) (shigh i) := by
  obtain ⟨n, hn⟩ := isd_between_extremal_nash hu
  exact ⟨n, fun slow shigh hl hh i =>
    ⟨⟨isNash_mem_isd hl.1 n i, fun t ht => (hn slow shigh hl hh i t ht).1⟩,
      ⟨isNash_mem_isd hh.1 n i, fun t ht => (hn slow shigh hl hh i t ht).2⟩⟩⟩

/-- **A unique equilibrium means dominance solvability** (Milgrom–Roberts 1990): if a game with
ordinal complements has a unique pure Nash equilibrium `s`, iterated strict dominance
eventually leaves exactly `s`. -/
theorem isd_eq_singleton_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) : ∃ n, ∀ i, isd u n i = {s i} := by
  obtain ⟨n, hn⟩ := isd_between_extremal_nash hu
  refine ⟨n, fun i => Set.eq_singleton_iff_unique_mem.2 ⟨isNash_mem_isd hs n i, fun t ht => ?_⟩⟩
  have hs' : IsNash u s ∧ ∀ y, IsNash u y → s ≤ y := ⟨hs, fun y hy => (huniq y hy).ge⟩
  have hs'' : IsNash u s ∧ ∀ y, IsNash u y → y ≤ s := ⟨hs, fun y hy => (huniq y hy).le⟩
  exact le_antisymm (hn s s hs' hs'' i t ht).2 (hn s s hs' hs'' i t ht).1

/-! ### Witness -/

/-- Best-response targets for the witness game, increasing in the opponent's action. -/
noncomputable def quadTarget : Fin 4 → ℝ := ![1, 9/5, 11/5, 12/5]

/-- A two-player game on `{0, 1, 2, 3}` with quadratic payoffs
`u i s = 2 x τ(y) − x²` (`x` own action, `y` the opponent's, `τ = quadTarget`), equivalent to
minimizing `(x − τ(y))²`. Best responses are `0 ↦ 1`, `1, 2, 3 ↦ 2`, so no action is dominant
at the start and the unique pure equilibrium is `(2, 2)`. (By hand, deletion takes two rounds:
`0` and `3` go first, then `1`; the formal statement below only asserts that some round leaves
`(2, 2)`.) -/
noncomputable def quadGame (i : Bool) (s : Bool → Fin 4) : ℝ :=
  2 * ((s i : ℕ) : ℝ) * quadTarget (s (!i)) - ((s i : ℕ) : ℝ) ^ 2

lemma quadTarget_mono : Monotone quadTarget := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [quadTarget] <;> norm_num

lemma quadGame_complements :
    HasStrategicComplements (S := fun _ : Bool => Fin 4) quadGame := by
  intro i s s' hss' t t' htt'
  have hT := quadTarget_mono (hss' (!i))
  have ht : ((t : ℕ) : ℝ) ≤ ((t' : ℕ) : ℝ) := by exact_mod_cast htt'
  have hne : (!i) ≠ i := by cases i <;> decide
  simp only [quadGame, update_self, update_of_ne hne]
  nlinarith

lemma quadGame_nash : IsNash (S := fun _ : Bool => Fin 4) quadGame fun _ => 2 := by
  intro i t
  have hne : (!i) ≠ i := by cases i <;> decide
  simp only [quadGame, update_self, update_of_ne hne]
  fin_cases t <;> simp [quadTarget] <;> norm_num

lemma quadGame_unique :
    ∀ s, IsNash (S := fun _ : Bool => Fin 4) quadGame s → s = fun _ => 2 := by
  intro s hs
  have h0 := hs false
  have h1 := hs true
  simp only [quadGame, update_self, Bool.not_false, Bool.not_true,
    update_of_ne (show true ≠ false by decide), update_of_ne (show false ≠ true by decide)] at h0 h1
  have e : s = fun b => if b then s true else s false := by funext b; cases b <;> rfl
  generalize s true = a at e h0 h1
  generalize s false = b at e h0 h1
  subst e
  clear hs
  revert h0 h1
  fin_cases a <;> fin_cases b <;> simp [quadTarget, Fin.forall_fin_succ] <;> norm_num

/-- In the witness game, iterated strict dominance eventually leaves only the unique
equilibrium `(2, 2)`. -/
theorem quadGame_dominance_solvable :
    ∃ n, ∀ i, isd (S := fun _ : Bool => Fin 4) quadGame n i = {2} :=
  isd_eq_singleton_of_unique_nash (hasOrdinalComplements_of_strategic quadGame_complements)
    quadGame_nash quadGame_unique

end Econ
