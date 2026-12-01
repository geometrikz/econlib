/-
# The equilibrium set of a supermodular game is a complete lattice (Zhou 1994)

Zhou (1994), *The set of Nash equilibria of a supermodular game is a complete lattice*, GEB
(main theorem); Topkis (1998), §4.2 and Vives (1990) for the existence of extremal equilibria.
Setting of `Games/Supermodular.lean`: finitely many players, each with a strategy set that is a
single finite chain (not a product of chains), pure strategies, and payoffs with increasing
differences between a player's own strategy and the whole profile
(stronger than Zhou's quasisupermodularity and single crossing).

Main results:
* `isBestResponse_max`, `isBestResponse_min` (Topkis): best responses rise in the strong set
  order. If `t` is a best response to `y`, `t'` to `y'`, and the opponents' strategies in `y`
  lie below those in `y'`, then `max t t'` is a best response to `y'` and `min t t'` to `y`.
* `exists_least_nash_above`: if `x` lies below its greatest best response, there is a least
  pure equilibrium above `x`; dually `exists_greatest_nash_below`.
* `nash_isLeast_upperBounds`, `nash_isGreatest_lowerBounds` (**Zhou 1994**, finite-chain case):
  every set `E` of pure equilibria has a least upper bound and a greatest lower bound **within
  the set of equilibria**; `nashCompleteLattice` packages this as a complete lattice structure on
  the subtype of pure equilibria, ordered componentwise; `nashCompleteLattice_sSup_isLeast` and
  `nashCompleteLattice_sInf_isGreatest` identify its suprema and infima.
* `isNash_sup`, `isNash_inf` and `isNash_sup_inf_of_twoPlayers`: with at most two players the
  componentwise maximum and minimum of two equilibria are equilibria (the equilibrium set is
  closed under `⊔` and `⊓`, i.e. a sublattice).
* `zhouGame_*`: a three-player `{0, 1}` game with strategic complements in which the
  equilibria `(0,1,0)` and `(1,0,0)` have componentwise maximum `(1,1,0)`, which is not an
  equilibrium; their join in the lattice of equilibria is `(1,1,1)`. So the equilibrium set is a
  complete lattice but not a sublattice of the strategy space.

Not formalized: Zhou's general setting (complete lattices of strategies, infinitely many
strategies, order upper semicontinuous quasisupermodular payoffs with single crossing). The
complete-lattice setting is `Games/NashTarski.lean` (greatest and least equilibria) and
`Games/NashZhou.lean` (Zhou's theorem, with order upper semicontinuity replaced by subcomplete
best responses).
-/
module

public import EconLean.Games.Supermodular
public import EconLean.Games.RationalizableTwoPlayer
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

omit [∀ i, LinearOrder (S i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- A best response depends only on the opponents' strategies. -/
theorem isBestResponse_update_iff (u : I → (∀ j, S j) → ℝ) (i : I) (s : ∀ j, S j) (a t : S i) :
    IsBestResponse u i (update s i a) t ↔ IsBestResponse u i s t := by
  simp only [IsBestResponse, update_idem]

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- Setting player `i`'s strategy to the same value preserves an order on the opponents. -/
theorem update_le_update {y y' : ∀ j, S j} {i : I} (hy : ∀ j, j ≠ i → y j ≤ y' j) (a : S i) :
    update y i a ≤ update y' i a := fun j => by
  by_cases h : j = i
  · subst h; simp
  · simp only [update_of_ne h]; exact hy j h

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- **Strong set order, upper half** (Topkis): with strategic complements, if `t` is a best
response to `y`, `t'` to `y'`, and `y ≤ y'` off player `i`, then `max t t'` is a best response
to `y'`. -/
theorem isBestResponse_max {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u) {i : I}
    {y y' : ∀ j, S j} (hy : ∀ j, j ≠ i → y j ≤ y' j) {t t' : S i}
    (ht : IsBestResponse u i y t) (ht' : IsBestResponse u i y' t') :
    IsBestResponse u i y' (max t t') := by
  rcases le_total t t' with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]
    intro t''
    have h1 := hu i _ _ (update_le_update hy t) t' t h
    simp only [update_idem] at h1
    have := ht t'
    have := ht' t''
    linarith

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- **Strong set order, lower half**: in the same situation `min t t'` is a best response to
`y`. -/
theorem isBestResponse_min {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u) {i : I}
    {y y' : ∀ j, S j} (hy : ∀ j, j ≠ i → y j ≤ y' j) {t t' : S i}
    (ht : IsBestResponse u i y t) (ht' : IsBestResponse u i y' t') :
    IsBestResponse u i y (min t t') := by
  rcases le_total t t' with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    intro t''
    have h1 := hu i _ _ (update_le_update hy t) t' t h
    simp only [update_idem] at h1
    have := ht t''
    have := ht' t
    linarith

omit [∀ i, LinearOrder (S i)] [∀ i, Nonempty (S i)] in
/-- Membership in `bestResponses`. -/
theorem mem_bestResponses {u : I → (∀ j, S j) → ℝ} {i : I} {s : ∀ j, S j} {t : S i} :
    t ∈ bestResponses u i s ↔ IsBestResponse u i s t := by
  simp [bestResponses, IsBestResponse]

/-- **Least equilibrium above `x`**: if every player's greatest best response to `x` is at
least her strategy in `x`, there is a pure equilibrium `s ≥ x` below every pure equilibrium
`s' ≥ x`. -/
theorem exists_least_nash_above [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) {x : ∀ j, S j} (hx : ∀ i, x i ≤ greatestBR u i x) :
    ∃ s, IsNash u s ∧ x ≤ s ∧ ∀ s', IsNash u s' → x ≤ s' → s ≤ s' := by
  have hne : ∀ y : {y : ∀ j, S j // x ≤ y}, ∀ i,
      ((bestResponses u i y.1).filter (x i ≤ ·)).Nonempty := fun y i =>
    ⟨greatestBR u i y.1, mem_filter.2 ⟨mem_bestResponses.2 (greatestBR_isBR u i _),
      (hx i).trans (greatestBR_mono hu i y.2)⟩⟩
  let G : {y : ∀ j, S j // x ≤ y} → {y : ∀ j, S j // x ≤ y} := fun y =>
    ⟨fun i => ((bestResponses u i y.1).filter (x i ≤ ·)).min' (hne y i),
      fun i => (mem_filter.1 (min'_mem _ (hne y i))).2⟩
  have hGbr : ∀ y i, IsBestResponse u i y.1 ((G y).1 i) ∧ x i ≤ (G y).1 i := fun y i => by
    have := mem_filter.1 (min'_mem _ (hne y i))
    exact ⟨mem_bestResponses.1 this.1, this.2⟩
  have hGmono : Monotone G := fun y y' hyy' i => by
    have hmin := isBestResponse_min hu (fun j _ => hyy' j) (hGbr y i).1 (hGbr y' i).1
    have hle : (G y).1 i ≤ min ((G y).1 i) ((G y').1 i) :=
      min'_le _ _ (mem_filter.2 ⟨mem_bestResponses.2 hmin, le_min (hGbr y i).2 (hGbr y' i).2⟩)
    exact hle.trans (min_le_right _ _)
  let F : {y : ∀ j, S j // x ≤ y}ᵒᵈ → {y : ∀ j, S j // x ≤ y}ᵒᵈ :=
    fun y => OrderDual.toDual (G (OrderDual.ofDual y))
  have hF : Monotone F := fun y y' h => hGmono h
  obtain ⟨z, hz, hmin⟩ := exists_greatest_fixed_of_mono hF (OrderDual.toDual ⟨x, le_rfl⟩)
    fun y => (OrderDual.ofDual y).2
  have hzG : G (OrderDual.ofDual z) = OrderDual.ofDual z := congrArg OrderDual.ofDual hz
  refine ⟨(OrderDual.ofDual z).1, (isNash_iff_bestResponse u _).2 fun i => ?_,
    (OrderDual.ofDual z).2, fun s' hs' hxs' => ?_⟩
  · have := (hGbr (OrderDual.ofDual z) i).1
    rwa [hzG] at this
  · have := hmin (OrderDual.toDual ⟨s', hxs'⟩) fun i => min'_le _ _ (mem_filter.2
      ⟨mem_bestResponses.2 ((isNash_iff_bestResponse u s').1 hs' i), hxs' i⟩)
    exact this

/-- **Greatest equilibrium below `x`**: if every player's least best response to `x` is at most
her strategy in `x`, there is a pure equilibrium `s ≤ x` above every pure equilibrium
`s' ≤ x`. -/
theorem exists_greatest_nash_below [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) {x : ∀ j, S j} (hx : ∀ i, leastBR u i x ≤ x i) :
    ∃ s, IsNash u s ∧ s ≤ x ∧ ∀ s', IsNash u s' → s' ≤ x → s' ≤ s := by
  have hne : ∀ y : {y : ∀ j, S j // y ≤ x}, ∀ i,
      ((bestResponses u i y.1).filter (· ≤ x i)).Nonempty := fun y i =>
    ⟨leastBR u i y.1, mem_filter.2 ⟨mem_bestResponses.2 (leastBR_isBR u i _),
      (leastBR_mono hu i y.2).trans (hx i)⟩⟩
  let G : {y : ∀ j, S j // y ≤ x} → {y : ∀ j, S j // y ≤ x} := fun y =>
    ⟨fun i => ((bestResponses u i y.1).filter (· ≤ x i)).max' (hne y i),
      fun i => (mem_filter.1 (max'_mem _ (hne y i))).2⟩
  have hGbr : ∀ y i, IsBestResponse u i y.1 ((G y).1 i) ∧ (G y).1 i ≤ x i := fun y i => by
    have := mem_filter.1 (max'_mem _ (hne y i))
    exact ⟨mem_bestResponses.1 this.1, this.2⟩
  have hGmono : Monotone G := fun y y' hyy' i => by
    have hmax := isBestResponse_max hu (fun j _ => hyy' j) (hGbr y i).1 (hGbr y' i).1
    have hle : max ((G y).1 i) ((G y').1 i) ≤ (G y').1 i :=
      le_max' ((bestResponses u i y'.1).filter (· ≤ x i)) _
        (mem_filter.2 ⟨mem_bestResponses.2 hmax, max_le (hGbr y i).2 (hGbr y' i).2⟩)
    exact (le_max_left _ _).trans hle
  obtain ⟨z, hz, hmax⟩ := exists_greatest_fixed_of_mono hGmono ⟨x, le_rfl⟩ fun y => y.2
  refine ⟨z.1, (isNash_iff_bestResponse u _).2 fun i => ?_, z.2, fun s' hs' hs'x => ?_⟩
  · have := (hGbr z i).1
    rwa [hz] at this
  · exact hmax ⟨s', hs'x⟩ fun i => le_max' _ _ (mem_filter.2
      ⟨mem_bestResponses.2 ((isNash_iff_bestResponse u s').1 hs' i), hs'x i⟩)

/-- **Joins in the equilibrium set** (Zhou 1994): every set `E` of pure equilibria has a least
upper bound among the pure equilibria. -/
theorem nash_isLeast_upperBounds [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ s, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} s := by
  classical
  let bot : ∀ j, S j := fun i => (univ : Finset (S i)).min' univ_nonempty
  have hbot : ∀ y, bot ≤ y := fun y i => min'_le _ _ (mem_univ _)
  let T : Finset (∀ j, S j) := insert bot E.toFinite.toFinset
  let x := T.sup' (insert_nonempty _ _) id
  have hTx : ∀ e ∈ E, e ≤ x := fun e he =>
    le_sup' (f := id) (mem_insert_of_mem (E.toFinite.mem_toFinset.2 he))
  have hxle : ∀ y, y ∈ upperBounds E → x ≤ y := fun y hy => sup'_le _ _ fun e he => by
    rcases mem_insert.1 he with rfl | he
    · exact hbot y
    · exact hy (E.toFinite.mem_toFinset.1 he)
  have hx : ∀ i, x i ≤ greatestBR u i x := fun i => by
    have : x ≤ fun i => greatestBR u i x := sup'_le _ _ fun e he => by
      rcases mem_insert.1 he with rfl | he
      · exact hbot _
      · have heE := E.toFinite.mem_toFinset.1 he
        intro j
        exact (le_greatestBR ((isNash_iff_bestResponse u e).1 (hE e heE) j)).trans
          (greatestBR_mono hu j (hTx e heE))
    exact this i
  obtain ⟨s, hs, hxs, hmin⟩ := exists_least_nash_above hu hx
  exact ⟨s, ⟨hs, fun e he => (hTx e he).trans hxs⟩,
    fun s' ⟨hs', hub⟩ => hmin s' hs' (hxle s' hub)⟩

/-- **Meets in the equilibrium set** (Zhou 1994): every set `E` of pure equilibria has a
greatest lower bound among the pure equilibria. -/
theorem nash_isGreatest_lowerBounds [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ s, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} s := by
  classical
  let top : ∀ j, S j := fun i => (univ : Finset (S i)).max' univ_nonempty
  have htop : ∀ y, y ≤ top := fun y i => le_max' _ _ (mem_univ _)
  let T : Finset (∀ j, S j) := insert top E.toFinite.toFinset
  let x := T.inf' (insert_nonempty _ _) id
  have hTx : ∀ e ∈ E, x ≤ e := fun e he =>
    inf'_le (f := id) (mem_insert_of_mem (E.toFinite.mem_toFinset.2 he))
  have hlex : ∀ y, y ∈ lowerBounds E → y ≤ x := fun y hy => le_inf' _ _ fun e he => by
    rcases mem_insert.1 he with rfl | he
    · exact htop y
    · exact hy (E.toFinite.mem_toFinset.1 he)
  have hx : ∀ i, leastBR u i x ≤ x i := fun i => by
    have : (fun i => leastBR u i x) ≤ x := le_inf' _ _ fun e he => by
      rcases mem_insert.1 he with rfl | he
      · exact htop _
      · have heE := E.toFinite.mem_toFinset.1 he
        intro j
        exact (leastBR_mono hu j (hTx e heE)).trans
          (leastBR_le ((isNash_iff_bestResponse u e).1 (hE e heE) j))
    exact this i
  obtain ⟨s, hs, hsx, hmax⟩ := exists_greatest_nash_below hu hx
  exact ⟨s, ⟨hs, fun e he => hsx.trans (hTx e he)⟩,
    fun s' ⟨hs', hlb⟩ => hmax s' hs' (hlex s' hlb)⟩

/-- **Zhou's theorem** (finite-chain case: finitely many players, each strategy set a finite
chain): with strategic complements the pure equilibria,
ordered componentwise, form a complete lattice. Suprema are taken within the equilibrium set
and need not be componentwise maxima (`zhouGame_sup_not_nash`). -/
@[instance_reducible]
noncomputable def nashCompleteLattice [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) : CompleteLattice {s // IsNash u s} :=
  letI : SupSet {s // IsNash u s} := ⟨fun E =>
    ⟨(nash_isLeast_upperBounds hu (Subtype.val '' E) (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose,
      (nash_isLeast_upperBounds hu (Subtype.val '' E)
        (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec.1.1⟩⟩
  completeLatticeOfSup _ fun E => by
    have h := (nash_isLeast_upperBounds hu (Subtype.val '' E)
      (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec
    refine ⟨fun e he => h.1.2 ⟨e, he, rfl⟩, fun y hy => h.2 ⟨y.2, ?_⟩⟩
    rintro _ ⟨e, he, rfl⟩
    exact hy he

/-- The order of `nashCompleteLattice` is the componentwise order. -/
theorem nashCompleteLattice_le_iff [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (s t : {s // IsNash u s}) :
    (nashCompleteLattice hu).le s t ↔ s.1 ≤ t.1 :=
  Iff.rfl

/-- The supremum of `E` in `nashCompleteLattice` is the least equilibrium that is a
componentwise upper bound of `E`. -/
theorem nashCompleteLattice_sSup_isLeast [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set {s // IsNash u s}) :
    IsLeast {s | IsNash u s ∧ s ∈ upperBounds (Subtype.val '' E)}
      ((nashCompleteLattice hu).sSup E).1 :=
  (nash_isLeast_upperBounds hu (Subtype.val '' E) (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec

/-- The infimum of `E` in `nashCompleteLattice` is the greatest equilibrium that is a
componentwise lower bound of `E`. -/
theorem nashCompleteLattice_sInf_isGreatest [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) (E : Set {s // IsNash u s}) :
    IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds (Subtype.val '' E)}
      ((nashCompleteLattice hu).sInf E).1 := by
  let _ : CompleteLattice {s // IsNash u s} := nashCompleteLattice hu
  have h := isGLB_sInf E
  refine ⟨⟨(sInf E).2, ?_⟩, fun s ⟨hs, hlb⟩ => ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact h.1 he
  · exact h.2 (show (⟨s, hs⟩ : {s // IsNash u s}) ∈ lowerBounds E from
      fun e he => hlb ⟨e, he, rfl⟩)

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- If the opponents of every player are ordered the same way in `s` and `s'` (all weakly
below or all weakly above), the componentwise maximum of two equilibria is an equilibrium. -/
theorem isNash_sup {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u) {s s' : ∀ j, S j}
    (hs : IsNash u s) (hs' : IsNash u s')
    (hcmp : ∀ i, (∀ j, j ≠ i → s j ≤ s' j) ∨ ∀ j, j ≠ i → s' j ≤ s j) :
    IsNash u (s ⊔ s') := by
  refine (isNash_iff_bestResponse u _).2 fun i => ?_
  have b := (isNash_iff_bestResponse u s).1 hs i
  have b' := (isNash_iff_bestResponse u s').1 hs' i
  rcases hcmp i with h | h
  · have hm := isBestResponse_max hu h b b'
    rw [← isBestResponse_update_iff u i (s ⊔ s') (s' i)] at ⊢
    have heq : update (s ⊔ s') i (s' i) = s' := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [update_of_ne hj, Pi.sup_apply, max_eq_right (h j hj)]
    rw [heq]; exact hm
  · have hm := isBestResponse_max hu h b' b
    rw [← isBestResponse_update_iff u i (s ⊔ s') (s i)] at ⊢
    have heq : update (s ⊔ s') i (s i) = s := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [update_of_ne hj, Pi.sup_apply, max_eq_left (h j hj)]
    rw [heq]; simpa [max_comm] using hm

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- Dually, under the same condition the componentwise minimum of two equilibria is an
equilibrium. -/
theorem isNash_inf {u : I → (∀ j, S j) → ℝ} (hu : HasStrategicComplements u) {s s' : ∀ j, S j}
    (hs : IsNash u s) (hs' : IsNash u s')
    (hcmp : ∀ i, (∀ j, j ≠ i → s j ≤ s' j) ∨ ∀ j, j ≠ i → s' j ≤ s j) :
    IsNash u (s ⊓ s') := by
  refine (isNash_iff_bestResponse u _).2 fun i => ?_
  have b := (isNash_iff_bestResponse u s).1 hs i
  have b' := (isNash_iff_bestResponse u s').1 hs' i
  rcases hcmp i with h | h
  · have hm := isBestResponse_min hu h b b'
    rw [← isBestResponse_update_iff u i (s ⊓ s') (s i)] at ⊢
    have heq : update (s ⊓ s') i (s i) = s := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [update_of_ne hj, Pi.inf_apply, min_eq_left (h j hj)]
    rw [heq]; exact hm
  · have hm := isBestResponse_min hu h b' b
    rw [← isBestResponse_update_iff u i (s ⊓ s') (s' i)] at ⊢
    have heq : update (s ⊓ s') i (s' i) = s' := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [update_of_ne hj, Pi.inf_apply, min_eq_right (h j hj)]
    rw [heq]; simpa [min_comm] using hm

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- With **at most two players** the componentwise maximum and the componentwise minimum of two
pure equilibria of a game with strategic complements are equilibria (a sublattice). -/
theorem isNash_sup_inf_of_twoPlayers (hI : AtMostTwoPlayers I) {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) {s s' : ∀ j, S j} (hs : IsNash u s) (hs' : IsNash u s') :
    IsNash u (s ⊔ s') ∧ IsNash u (s ⊓ s') := by
  have hcmp : ∀ i, (∀ j, j ≠ i → s j ≤ s' j) ∨ ∀ j, j ≠ i → s' j ≤ s j := fun i => by
    by_cases h : ∃ j, j ≠ i
    · obtain ⟨j, hj⟩ := h
      rcases le_total (s j) (s' j) with hle | hle
      · exact Or.inl fun k hk => (hI i j k hj hk) ▸ hle
      · exact Or.inr fun k hk => (hI i j k hj hk) ▸ hle
    · push Not at h
      exact Or.inl fun j hj => absurd (h j) hj
  exact ⟨isNash_sup hu hs hs' hcmp, isNash_inf hu hs hs' hcmp⟩

/-! ### Witness: the equilibrium set need not be a sublattice -/

/-- Payoffs of `zhouGame` (strategies `0 < 1`): players `0` and `1` get `s₀ s₂` and `s₁ s₂`
(each is indifferent when player `2` plays `0`); player `2` gets `s₂ (2 s₀ s₁ − 1)`, so she
plays `1` only if both others do. -/
def zhouGame : Fin 3 → (Fin 3 → Fin 2) → ℝ := fun i s =>
  if i = 2 then ((s 2 : ℕ) : ℝ) * (2 * ((s 0 : ℕ) : ℝ) * ((s 1 : ℕ) : ℝ) - 1)
  else ((s i : ℕ) : ℝ) * (s 2 : ℕ)

theorem zhouGame_complements : HasStrategicComplements zhouGame := by
  intro i s s' hss' t t' htt'
  have c : ∀ j, ((s j : ℕ) : ℝ) ≤ ((s' j : ℕ) : ℝ) := fun j => by exact_mod_cast hss' j
  have ht : ((t : ℕ) : ℝ) ≤ ((t' : ℕ) : ℝ) := by exact_mod_cast htt'
  have n : ∀ j, (0 : ℝ) ≤ ((s j : ℕ) : ℝ) := fun _ => Nat.cast_nonneg _
  have n' : ∀ j, (0 : ℝ) ≤ ((s' j : ℕ) : ℝ) := fun _ => Nat.cast_nonneg _
  fin_cases i <;> simp [zhouGame, update]
  · nlinarith [c 2, mul_le_mul_of_nonneg_left (c 2) (sub_nonneg.2 ht)]
  · nlinarith [c 2, mul_le_mul_of_nonneg_left (c 2) (sub_nonneg.2 ht)]
  · have h01 : ((s 0 : ℕ) : ℝ) * (s 1 : ℕ) ≤ ((s' 0 : ℕ) : ℝ) * (s' 1 : ℕ) :=
      mul_le_mul (c 0) (c 1) (n 1) (n' 0)
    nlinarith [mul_le_mul_of_nonneg_left h01 (sub_nonneg.2 ht)]

theorem zhouGame_isNash_010 : IsNash zhouGame ![0, 1, 0] := by
  intro i t; fin_cases i <;> fin_cases t <;> simp [zhouGame, update]

theorem zhouGame_isNash_100 : IsNash zhouGame ![1, 0, 0] := by
  intro i t; fin_cases i <;> fin_cases t <;> simp [zhouGame, update]

theorem zhouGame_isNash_111 : IsNash zhouGame ![1, 1, 1] := by
  intro i t; fin_cases i <;> fin_cases t <;> simp [zhouGame, update]

theorem zhouGame_not_isNash_110 : ¬ IsNash zhouGame ![1, 1, 0] := by
  intro h
  have := h 2 1
  simp [zhouGame, update] at this

/-- **The equilibrium set is not a sublattice**: the componentwise maximum of the equilibria
`(0,1,0)` and `(1,0,0)` is `(1,1,0)`, which is not an equilibrium. -/
theorem zhouGame_sup_not_nash :
    IsNash zhouGame ![0, 1, 0] ∧ IsNash zhouGame ![1, 0, 0] ∧
      (![0, 1, 0] ⊔ ![1, 0, 0] : Fin 3 → Fin 2) = ![1, 1, 0] ∧ ¬ IsNash zhouGame ![1, 1, 0] := by
  refine ⟨zhouGame_isNash_010, zhouGame_isNash_100, ?_, zhouGame_not_isNash_110⟩
  funext j; fin_cases j <;> decide

/-- In the lattice of equilibria of `zhouGame`, the join of `(0,1,0)` and `(1,0,0)` is
`(1,1,1)`. -/
theorem zhouGame_join :
    IsLeast {s | IsNash zhouGame s ∧ s ∈ upperBounds {![0, 1, 0], ![1, 0, 0]}} ![1, 1, 1] := by
  refine ⟨⟨zhouGame_isNash_111, ?_⟩, ?_⟩
  · rintro s (rfl | rfl) <;> intro j <;> fin_cases j <;> decide
  · rintro s ⟨hs, hub⟩
    have one : ∀ x : Fin 2, 1 ≤ x → x = 1 := by decide
    have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have h0 : s 0 = 1 := one _ (hub (Set.mem_insert_of_mem _ rfl) 0)
    have h1 : s 1 = 1 := one _ (hub (Set.mem_insert _ _) 1)
    rcases two (s 2) with h2 | h2
    · exfalso
      apply zhouGame_not_isNash_110
      convert hs using 1
      funext j; fin_cases j <;> simp [h0, h1, h2]
    · intro j; fin_cases j <;> simp [h0, h1, h2]

/-- In `nashCompleteLattice` for `zhouGame`, the join of `(0,1,0)` and `(1,0,0)` is `(1,1,1)`,
not their componentwise maximum `(1,1,0)`. -/
theorem zhouGame_nashCompleteLattice_sup :
    ((nashCompleteLattice zhouGame_complements).sup ⟨![0, 1, 0], zhouGame_isNash_010⟩
      ⟨![1, 0, 0], zhouGame_isNash_100⟩).1 = ![1, 1, 1] := by
  have h := nashCompleteLattice_sSup_isLeast zhouGame_complements
    {⟨![0, 1, 0], zhouGame_isNash_010⟩, ⟨![1, 0, 0], zhouGame_isNash_100⟩}
  have himg : (Subtype.val '' ({⟨![0, 1, 0], zhouGame_isNash_010⟩,
      ⟨![1, 0, 0], zhouGame_isNash_100⟩} : Set {s // IsNash zhouGame s})) =
      {![0, 1, 0], ![1, 0, 0]} := by
    simp [Set.image_insert_eq]
  rw [himg] at h
  exact h.unique zhouGame_join

end Econ
