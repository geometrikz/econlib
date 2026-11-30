/-
# Adaptive learning in supermodular games (Milgrom–Roberts 1990)

Milgrom and Roberts (1990), *Rationalizability, Learning, and Equilibrium in Games with
Strategic Complementarities*, Econometrica (adaptive dynamic processes and their Thm. 8);
Milgrom and Roberts (1991), *Adaptive and Sophisticated Learning in Normal Form Games*, Games and
Economic Behavior (sequences consistent with adaptive learning); Milgrom and Shannon (1994) for
the ordinal (single-crossing) form of complements used here.

Two notions of adaptive play, for every date `T` and from some date `T'` on:
* `IsAdaptive` (the played-set form of Milgrom–Roberts 1991, with pure dominators): every
  player's action is not strictly dominated, by a pure strategy, against the set of profiles
  played in `[T, t)`.
* `IsAdaptiveHull` (Milgrom–Roberts 1990): the same against the order interval
  `[inf, sup]` spanned coordinatewise by that set (`orderHull`). The interval is larger, so fewer
  actions are dominated and more processes qualify: `IsAdaptive.isAdaptiveHull`.

Players eventually stop using strategies that are bad against all recent play, however they form
forecasts. Cournot best-response dynamics with simultaneous moves are an example
(`isAdaptive_of_cournot`), and every finite game has one (`greatestCournot_isAdaptive`). Pure
dominance deletes fewer strategies than mixed dominance, so these notions are implied by their
mixed-dominator versions.

In a finite game with ordinal strategic complements (`HasOrdinalComplements`; Milgrom–Roberts
assume cardinal supermodularity, which implies it), for any process with `IsAdaptiveHull`:

* `adaptive_le_upperIter`, `lowerIter_le_adaptive`: for every `k`, play eventually lies between
  the `k`-th lower and upper best-response iterates (`Games/SupermodularISD`).
* `adaptive_between_extremal_nash` (Milgrom–Roberts Thm. 8): play eventually lies between the
  least and the greatest pure Nash equilibrium; `exists_adaptive_between_extremal_nash` also
  produces those equilibria.
* `adaptive_eventually_eq_of_unique_nash`: with a unique pure equilibrium, every adaptive
  process reaches it in finite time and stays there; `cournot_eventually_eq_of_unique_nash`
  for best-response dynamics.
* Witnesses: `quadBRDynamics` (greatest best-response dynamics in `quadGame` from any start)
  is adaptive and reaches the unique equilibrium `(2, 2)` (`quadBRDynamics_eventually_eq`,
  through the general theorem). In the pure coordination game `coordGame`, the process
  alternating between the two equilibria is adaptive and never converges
  (`coordCycle_isAdaptive`, `coordCycle_not_eventually_const`): Thm. 8 gives bounds, not
  convergence.

Dominance here is by pure strategies. Milgrom–Roberts allow complete-lattice strategy spaces and
state the result with `liminf`/`limsup`; with finite chains and finitely many players,
"eventually between" is the same thing. Alternating-move dynamics, fictitious play and other
forecast-based processes (fictitious play is adaptive in this sense) are not treated. Without
complements the conclusions fail: Cournot play can cycle around a unique equilibrium.
-/
module

public import EconLean.Games.SupermodularISD

@[expose] public section

namespace Econ

open Finset Function

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

/-- `t` is **not strictly dominated against `X`** (a set of profiles): no pure strategy does
strictly better than `t` against every profile in `X`. Against the empty set every action counts
as dominated (any `t'` vacuously beats it), so this never holds for `X = ∅`. -/
def UndominatedAgainst (u : I → (∀ j, S j) → ℝ) (X : Set (∀ j, S j)) (i : I) (t : S i) : Prop :=
  ¬ ∃ t' : S i, ∀ s ∈ X, u i (update s i t) < u i (update s i t')

/-- The profiles played at dates in `[T, t)`. -/
def playedBetween (x : ℕ → ∀ j, S j) (T t : ℕ) : Set (∀ j, S j) :=
  {y | ∃ r, T ≤ r ∧ r < t ∧ x r = y}

/-- The **order interval spanned by `X`**, coordinatewise: profiles each of whose coordinates
lies between some `a j` and some `b j` with `a, b ∈ X`. For finite nonempty `X` this is
`[inf X, sup X]`; it is empty when `X` is. -/
def orderHull (X : Set (∀ j, S j)) : Set (∀ j, S j) :=
  {y | ∀ j, (∃ a ∈ X, a j ≤ y j) ∧ ∃ b ∈ X, y j ≤ b j}

omit [DecidableEq I] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- A set lies in its order interval. -/
theorem subset_orderHull (X : Set (∀ j, S j)) : X ⊆ orderHull X :=
  fun y hy _ => ⟨⟨y, hy, le_rfl⟩, ⟨y, hy, le_rfl⟩⟩

omit [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- Undominated against a smaller set implies undominated against a larger one. -/
theorem UndominatedAgainst.mono {u : I → (∀ j, S j) → ℝ} {X Y : Set (∀ j, S j)} (hXY : X ⊆ Y)
    {i : I} {t : S i} (h : UndominatedAgainst u X i t) : UndominatedAgainst u Y i t :=
  fun ⟨t', ht'⟩ => h ⟨t', fun s hs => ht' s (hXY hs)⟩

/-- A sequence of play is **consistent with adaptive learning** (Milgrom–Roberts 1990): for every
date `T` there is a date `T'` after which every player's action is not strictly dominated against
the profiles played since `T`. Since an empty window makes every action dominated, `T'` must
exceed `T`, as in Milgrom–Roberts. One `T'` serves all players (with finitely many players this
is the same as one per player). -/
def IsAdaptive (u : I → (∀ j, S j) → ℝ) (x : ℕ → ∀ j, S j) : Prop :=
  ∀ T, ∃ T', ∀ t, T' ≤ t → ∀ i, UndominatedAgainst u (playedBetween x T t) i (x t i)

/-- An **adaptive dynamic process** (Milgrom–Roberts 1990): like `IsAdaptive`, but dominance is
judged against the order interval spanned by recent play. -/
def IsAdaptiveHull (u : I → (∀ j, S j) → ℝ) (x : ℕ → ∀ j, S j) : Prop :=
  ∀ T, ∃ T', ∀ t, T' ≤ t → ∀ i, UndominatedAgainst u (orderHull (playedBetween x T t)) i (x t i)

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- The played-set notion implies the interval notion. -/
theorem IsAdaptive.isAdaptiveHull {u : I → (∀ j, S j) → ℝ} {x : ℕ → ∀ j, S j}
    (hx : IsAdaptive u x) : IsAdaptiveHull u x := fun T => by
  obtain ⟨T', hT'⟩ := hx T
  exact ⟨T', fun t ht i => (hT' t ht i).mono (subset_orderHull _)⟩

omit [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- **Cournot dynamics are adaptive**: if each player's action at `t + 1` is a best response to
the profile at `t`, the sequence is consistent with adaptive learning (with `T' = T + 1`). -/
theorem isAdaptive_of_cournot {u : I → (∀ j, S j) → ℝ} {x : ℕ → ∀ j, S j}
    (h : ∀ t i, IsBestResponse u i (x t) (x (t + 1) i)) : IsAdaptive u x := by
  intro T
  refine ⟨T + 1, fun t ht i ⟨t', hdom⟩ => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  have := hdom (x r) ⟨r, by omega, by omega, rfl⟩
  exact absurd (h r i t') (not_le.2 this)

/-- A strategy above the greatest best response to `z` does strictly worse than it against
every profile below `z` (single crossing). -/
theorem lt_greatestBR_of_lt {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {i : I} {z : ∀ j, S j} {t : S i} (ht : greatestBR u i z < t) {s : ∀ j, S j} (hs : s ≤ z) :
    u i (update s i t) < u i (update s i (greatestBR u i z)) := by
  have hz : u i (update z i t) < u i (update z i (greatestBR u i z)) := by
    by_contra hle
    push Not at hle
    have hbr : IsBestResponse u i z t := fun t'' => (greatestBR_isBR u i z t'').trans hle
    exact absurd (le_greatestBR hbr) (not_le.2 ht)
  by_contra h
  push Not at h
  have := (hu i _ t ht.le s z hs).1 h
  linarith

/-- A strategy below the least best response to `z` does strictly worse than it against every
profile above `z` (single crossing). -/
theorem lt_leastBR_of_lt {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {i : I} {z : ∀ j, S j} {t : S i} (ht : t < leastBR u i z) {s : ∀ j, S j} (hs : z ≤ s) :
    u i (update s i t) < u i (update s i (leastBR u i z)) := by
  have hz : u i (update z i t) < u i (update z i (leastBR u i z)) := by
    by_contra hle
    push Not at hle
    have hbr : IsBestResponse u i z t := fun t'' => (leastBR_isBR u i z t'').trans hle
    exact absurd (leastBR_le hbr) (not_le.2 ht)
  exact (hu i t _ ht.le z s hs).2 hz

/-- **Adaptive play is eventually below every upper iterate** (one date for all players). -/
theorem adaptive_le_upperIter {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) (k : ℕ) :
    ∃ T, ∀ t, T ≤ t → x t ≤ upperIter u k := by
  induction k with
  | zero => exact ⟨0, fun t _ i => (univ : Finset (S i)).le_max' _ (mem_univ _)⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := hx T
    refine ⟨T', fun t ht i => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hT' t ht i ⟨greatestBR u i (upperIter u k), fun s hs => ?_⟩
    refine lt_greatestBR_of_lt hu hlt fun j => ?_
    obtain ⟨b, ⟨r, hr, -, rfl⟩, hb⟩ := (hs j).2
    exact hb.trans (hT r hr j)

/-- **Adaptive play is eventually above every lower iterate.** -/
theorem lowerIter_le_adaptive {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) (k : ℕ) :
    ∃ T, ∀ t, T ≤ t → lowerIter u k ≤ x t := by
  induction k with
  | zero => exact ⟨0, fun t _ i => (univ : Finset (S i)).min'_le _ (mem_univ _)⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := hx T
    refine ⟨T', fun t ht i => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hT' t ht i ⟨leastBR u i (lowerIter u k), fun s hs => ?_⟩
    refine lt_leastBR_of_lt hu hlt fun j => ?_
    obtain ⟨a, ⟨r, hr, -, rfl⟩, ha⟩ := (hs j).1
    exact (hT r hr j).trans ha

/-- **Adaptive play eventually lies between the extremal equilibria** (Milgrom–Roberts 1990,
Thm. 8, with ordinal complements and finite chains): if `slow` and `shigh` are the least and
greatest pure Nash equilibria, then from some date on `slow ≤ x t ≤ shigh`. -/
theorem adaptive_between_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x)
    {slow shigh : ∀ j, S j} (hlow : IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s)
    (hhigh : IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) :
    ∃ T, ∀ t, T ≤ t → slow ≤ x t ∧ x t ≤ shigh := by
  obtain ⟨m, hm⟩ := exists_upperIter_nash hu
  obtain ⟨m', hm'⟩ := exists_lowerIter_nash hu
  obtain ⟨T, hT⟩ := adaptive_le_upperIter hu hx m
  obtain ⟨T', hT'⟩ := lowerIter_le_adaptive hu hx m'
  exact ⟨max T T', fun t ht => ⟨(hlow.2 _ hm').trans (hT' t (le_of_max_le_right ht)),
    (hT t (le_of_max_le_left ht)).trans (hhigh.2 _ hm)⟩⟩

/-- **Milgrom–Roberts Thm. 8, self-contained**: in a finite game with ordinal complements there
are a least and a greatest pure Nash equilibrium, and every adaptive process eventually lies
between them. -/
theorem exists_adaptive_between_extremal_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) :
    ∃ slow shigh : ∀ j, S j, (IsNash u slow ∧ ∀ s, IsNash u s → slow ≤ s) ∧
      (IsNash u shigh ∧ ∀ s, IsNash u s → s ≤ shigh) ∧
      ∃ T, ∀ t, T ≤ t → slow ≤ x t ∧ x t ≤ shigh := by
  obtain ⟨slow, hlow⟩ := ordinal_least_nash hu
  obtain ⟨shigh, hhigh⟩ := ordinal_greatest_nash hu
  exact ⟨slow, shigh, hlow, hhigh, adaptive_between_extremal_nash hu hx hlow hhigh⟩

/-- **Convergence with a unique equilibrium**: in a game with ordinal complements and a unique
pure Nash equilibrium `s`, every process consistent with adaptive learning reaches `s` in finite
time and stays there. -/
theorem adaptive_eventually_eq_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) {x : ℕ → ∀ j, S j} (hx : IsAdaptiveHull u x) :
    ∃ T, ∀ t, T ≤ t → x t = s := by
  obtain ⟨T, hT⟩ := adaptive_between_extremal_nash hu hx
    ⟨hs, fun y hy => (huniq y hy).ge⟩ ⟨hs, fun y hy => (huniq y hy).le⟩
  exact ⟨T, fun t ht => le_antisymm (hT t ht).2 (hT t ht).1⟩

/-- **Cournot dynamics converge with a unique equilibrium** in a game with ordinal
complements. -/
theorem cournot_eventually_eq_of_unique_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) {s : ∀ j, S j} (hs : IsNash u s)
    (huniq : ∀ s', IsNash u s' → s' = s) {x : ℕ → ∀ j, S j}
    (h : ∀ t i, IsBestResponse u i (x t) (x (t + 1) i)) : ∃ T, ∀ t, T ≤ t → x t = s :=
  adaptive_eventually_eq_of_unique_nash hu hs huniq (isAdaptive_of_cournot h).isAdaptiveHull

/-- Greatest best-response (Cournot) dynamics from `x₀`, in any finite game. -/
noncomputable def greatestCournot (u : I → (∀ j, S j) → ℝ) (x₀ : ∀ j, S j) : ℕ → ∀ j, S j
  | 0 => x₀
  | t + 1 => fun i => greatestBR u i (greatestCournot u x₀ t)

/-- **Adaptive processes exist in every finite game**: greatest best-response dynamics. -/
theorem greatestCournot_isAdaptive (u : I → (∀ j, S j) → ℝ) (x₀ : ∀ j, S j) :
    IsAdaptive u (greatestCournot u x₀) :=
  isAdaptive_of_cournot fun _ i => greatestBR_isBR u i _

/-! ### Witness -/

/-- Greatest best-response adjustment ("Cournot dynamics") in `quadGame`, from an arbitrary
starting profile. -/
noncomputable def quadBRDynamics (x₀ : Bool → Fin 4) : ℕ → Bool → Fin 4
  | 0 => x₀
  | t + 1 => fun i => greatestBR (S := fun _ : Bool => Fin 4) quadGame i (quadBRDynamics x₀ t)

theorem quadBRDynamics_isAdaptive (x₀ : Bool → Fin 4) :
    IsAdaptive (S := fun _ : Bool => Fin 4) quadGame (quadBRDynamics x₀) :=
  isAdaptive_of_cournot fun _ i => greatestBR_isBR _ i _

/-- From any starting profile, best-response dynamics in `quadGame` reach the unique
equilibrium `(2, 2)` in finite time. -/
theorem quadBRDynamics_eventually_eq (x₀ : Bool → Fin 4) :
    ∃ T, ∀ t, T ≤ t → quadBRDynamics x₀ t = fun _ => 2 :=
  cournot_eventually_eq_of_unique_nash (hasOrdinalComplements_of_strategic quadGame_complements)
    quadGame_nash quadGame_unique fun _ i => greatestBR_isBR _ i _

/-- Pure coordination: both players get `1` if they match and `0` otherwise. -/
def coordGame (_ : Bool) (s : Bool → Bool) : ℝ := if s false = s true then 1 else 0

/-- Alternate between the two equilibria `(false, false)` and `(true, true)`. -/
def coordCycle (t : ℕ) : Bool → Bool := fun _ => decide (t % 2 = 1)

theorem coordGame_isNash (b : Bool) : IsNash (S := fun _ : Bool => Bool) coordGame fun _ => b := by
  intro i t
  cases i <;> cases t <;> cases b <;> simp [coordGame, update]

/-- The alternating process is adaptive: once the window holds both equilibria, each action is a
best response to one of them, so neither is dominated. -/
theorem coordCycle_isAdaptive : IsAdaptive (S := fun _ : Bool => Bool) coordGame coordCycle := by
  intro T
  refine ⟨T + 2, fun t ht i ⟨t', hdom⟩ => ?_⟩
  -- the window `[T, t)` contains a date `r` (`t - 2`) where both played `coordCycle t i`, and
  -- against that profile `coordCycle t i` is optimal
  have hr : ∃ r, T ≤ r ∧ r < t ∧ coordCycle r = fun _ => coordCycle t i := by
    by_cases h : (t - 1) % 2 = t % 2
    · omega
    · refine ⟨t - 2, by omega, by omega, ?_⟩
      funext _
      simp only [coordCycle]
      congr 1
      apply propext
      omega
  obtain ⟨r, hr1, hr2, hr3⟩ := hr
  have := hdom (coordCycle r) ⟨r, hr1, hr2, rfl⟩
  rw [hr3] at this
  have h2 := coordGame_isNash (coordCycle t i) i t'
  simp only [update_eq_self] at this h2
  linarith

/-- The alternating process never settles down. -/
theorem coordCycle_not_eventually_const :
    ¬ ∃ (T : ℕ) (s : Bool → Bool), ∀ t, T ≤ t → coordCycle t = s := by
  rintro ⟨T, s, h⟩
  have h1 := congrFun ((h T le_rfl).trans (h (T + 1) (by omega)).symm) false
  simp only [coordCycle, decide_eq_decide] at h1
  omega

end Econ
