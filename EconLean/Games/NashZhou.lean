/-
# Zhou's theorem: the equilibrium set of a game with strategic complements is a complete lattice

Zhou (1994), *The set of Nash equilibria of a supermodular game is a complete lattice*, GEB
(main theorem); cf. Vives (1990) for supermodular games and Milgrom–Shannon (1994, Thm. 12) for
the extremal equilibria (`Games/NashTarski.lean`). Setting of `Games/NashTarski.lean`: complete
lattice strategy sets, payoffs quasisupermodular in the own strategy with single crossing in
(own strategy; profile); the profile's own coordinate is ignored by `ownPayoff`, so this is
single crossing in (own strategy; opponents' strategies).

* `HasSubcompleteBR u`: every player's best-response set is nonempty and contains the supremum
  and infimum of each nonempty subset (a *subcomplete* sublattice; Zhou's hypothesis, implied on
  complete lattices by order upper semicontinuity of the payoff in the own strategy together
  with quasisupermodularity; derived for complete chains in `Games/NashZhouUSC.lean`).
* `nash_isLeast_upperBounds_complete` (**Zhou**): every set `E` of pure equilibria has a least
  upper bound **within the set of pure equilibria** (componentwise order); dually
  `nash_isGreatest_lowerBounds_complete`. The proof applies Tarski to the monotone map sending
  `x` to the profile of least best responses to `x ⊔ sup E` that lie above `sup E`
  (`quasisupermodularity` is also used, with single crossing, to compare best responses across
  profiles).
* `nashCompleteLatticeOn`: the pure equilibria form a complete lattice;
  `nashCompleteLatticeOn_sSup_isLeast`, `nashCompleteLatticeOn_sInf_isGreatest` identify its
  suprema and infima.
* `hasSubcompleteBR_of_finite`, `nash_isLeast_upperBounds_finite` and
  `nash_isGreatest_lowerBounds_finite`: with finite strategy sets (any finite lattices, not only
  chains) the hypothesis holds automatically. Mathematically this generalizes
  `nash_isLeast_upperBounds` of `Games/NashLattice.lean` (finite chains, increasing differences)
  to finite lattices with the ordinal conditions; no Lean bridge between the two is given.

As `zhouGame` in `Games/NashLattice.lean` shows, suprema are taken within the equilibrium set and
need not be componentwise suprema.
-/
module

public import EconLean.Games.NashTarski

@[expose] public section

namespace Econ

open Function

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLattice (S i)]

/-- **Subcomplete best responses** (Zhou 1994): each best-response set is nonempty and contains
the supremum and infimum of each of its nonempty subsets. -/
def HasSubcompleteBR (u : I → (∀ j, S j) → ℝ) : Prop :=
  ∀ i s, (∃ a, IsBestResponse u i s a) ∧
    ∀ A : Set (S i), A.Nonempty → A ⊆ {a | IsBestResponse u i s a} →
      IsBestResponse u i s (sSup A) ∧ IsBestResponse u i s (sInf A)

theorem hasGreatestBR_of_subcomplete {u : I → (∀ j, S j) → ℝ} (h : HasSubcompleteBR u) :
    HasGreatestBR u := fun i s => by
  obtain ⟨a, ha⟩ := (h i s).1
  exact ((h i s).2 _ ⟨a, ha⟩ subset_rfl).1

theorem hasLeastBR_of_subcomplete {u : I → (∀ j, S j) → ℝ} (h : HasSubcompleteBR u) :
    HasLeastBR u := fun i s => by
  obtain ⟨a, ha⟩ := (h i s).1
  exact ((h i s).2 _ ⟨a, ha⟩ subset_rfl).2

/-- With finite strategy sets, quasisupermodularity makes best responses subcomplete. -/
theorem hasSubcompleteBR_of_finite [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) : HasSubcompleteBR u := fun i s => by
  refine ⟨exists_bestResponse_of_finite u i s, fun A hA hAB => ⟨?_, ?_⟩⟩
  · have hc : SupClosed {a | IsBestResponse u i s a} := fun a ha b hb =>
      (bestResponse_inf_sup_self (hq i) ha hb).2
    exact hc.sSup_mem_of_nonempty (Set.toFinite _) hA hAB
  · have hc : InfClosed {a | IsBestResponse u i s a} := fun a ha b hb =>
      (bestResponse_inf_sup_self (hq i) ha hb).1
    exact hc.sInf_mem_of_nonempty (Set.toFinite _) hA hAB

section Zhou

variable {u : I → (∀ j, S j) → ℝ}

/-- **Zhou's theorem, suprema** (1994). Every set `E` of pure equilibria has a least
upper bound within the set of pure equilibria. -/
theorem nash_isLeast_upperBounds_complete (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u)
    (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} z := by
  set xb := sSup E
  -- best responses to `x ⊔ xb` lying above `xb`
  set T : ∀ i, (∀ j, S j) → Set (S i) :=
    fun i x => {a | IsBestResponse u i (x ⊔ xb) a ∧ xb i ≤ a}
  have hne : ∀ i x, (T i x).Nonempty := by
    intro i x
    obtain ⟨b, hb⟩ := (hsc i (x ⊔ xb)).1
    set A : Set (S i) := insert b ((fun e : ∀ j, S j => e i ⊔ b) '' E)
    have hAB : A ⊆ {a | IsBestResponse u i (x ⊔ xb) a} := by
      rintro a (rfl | ⟨e, he, rfl⟩)
      · exact hb
      · have hey : e ≤ x ⊔ xb := (le_sSup he).trans le_sup_right
        exact (bestResponse_inf_sup (hq i) (hs i) hey
          ((isNash_iff_bestResponse u e).1 (hE e he) i) hb).2
    refine ⟨sSup A, ((hsc i _).2 A ⟨b, Set.mem_insert _ _⟩ hAB).1, ?_⟩
    show sSup E i ≤ sSup A
    rw [sSup_apply]
    exact iSup_le fun e => le_sup_left.trans
      (le_sSup (Set.mem_insert_of_mem _ ⟨e.1, e.2, rfl⟩))
  have hmem : ∀ i x, sInf (T i x) ∈ T i x := fun i x =>
    ⟨((hsc i _).2 (T i x) (hne i x) fun _ ha => ha.1).2, le_sInf fun _ ha => ha.2⟩
  let Ψ : (∀ j, S j) →o (∀ j, S j) :=
    { toFun := fun x i => sInf (T i x)
      monotone' := fun x x' h i => by
        have hxx : x ⊔ xb ≤ x' ⊔ xb := sup_le_sup_right h _
        have h1 := (bestResponse_inf_sup (hq i) (hs i) hxx (hmem i x).1 (hmem i x').1).1
        exact (sInf_le (show sInf (T i x) ⊓ sInf (T i x') ∈ T i x from
          ⟨h1, le_inf (hmem i x).2 (hmem i x').2⟩)).trans inf_le_right }
  have hz : Ψ Ψ.lfp = Ψ.lfp := Ψ.map_lfp
  have hxz : xb ≤ Ψ.lfp := fun i => by
    rw [← hz]
    exact (hmem i _).2
  have hsup : Ψ.lfp ⊔ xb = Ψ.lfp := sup_eq_left.2 hxz
  refine ⟨Ψ.lfp, ⟨(isNash_iff_bestResponse u _).2 fun i => ?_,
    fun e he => (le_sSup he).trans hxz⟩, fun y ⟨hy, hyE⟩ => Ψ.lfp_le fun i => ?_⟩
  · have h := (hmem i Ψ.lfp).1
    rw [hsup] at h
    have e : sInf (T i Ψ.lfp) = Ψ.lfp i := congrFun hz i
    exact e ▸ h
  · have hxy : xb ≤ y := sSup_le hyE
    refine sInf_le ⟨?_, hxy i⟩
    rw [sup_eq_left.2 hxy]
    exact (isNash_iff_bestResponse u y).1 hy i

/-- **Zhou's theorem, infima**, dually: every set of pure equilibria has a greatest lower bound
within the set of pure equilibria. -/
theorem nash_isGreatest_lowerBounds_complete (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u)
    (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} z := by
  -- the least upper bound of the equilibrium lower bounds of `E`
  obtain ⟨z, ⟨hz, hzub⟩, hzl⟩ := nash_isLeast_upperBounds_complete hq hs hsc
    {s | IsNash u s ∧ s ∈ lowerBounds E} fun _ h => h.1
  refine ⟨z, ⟨hz, fun e he => hzl ⟨hE e he, fun s hs => hs.2 he⟩⟩, fun s hs => hzub hs⟩

/-- **Zhou's theorem** (1994): under the Milgrom–Shannon conditions with subcomplete best
responses, the pure equilibria, ordered componentwise, form a complete lattice. -/
@[instance_reducible]
noncomputable def nashCompleteLatticeOn (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u) :
    CompleteLattice {s // IsNash u s} :=
  letI : SupSet {s // IsNash u s} := ⟨fun E =>
    ⟨(nash_isLeast_upperBounds_complete hq hs hsc (Subtype.val '' E)
        (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose,
      (nash_isLeast_upperBounds_complete hq hs hsc (Subtype.val '' E)
        (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec.1.1⟩⟩
  completeLatticeOfSup _ fun E => by
    have h := (nash_isLeast_upperBounds_complete hq hs hsc (Subtype.val '' E)
      (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec
    refine ⟨fun e he => h.1.2 ⟨e, he, rfl⟩, fun y hy => h.2 ⟨y.2, ?_⟩⟩
    rintro _ ⟨e, he, rfl⟩
    exact hy he

/-- The order of `nashCompleteLatticeOn` is the componentwise order. -/
theorem nashCompleteLatticeOn_le_iff (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u)
    (s t : {s // IsNash u s}) : (nashCompleteLatticeOn hq hs hsc).le s t ↔ s.1 ≤ t.1 :=
  Iff.rfl

/-- The supremum of `E` in `nashCompleteLatticeOn` is the least equilibrium above `E`. -/
theorem nashCompleteLatticeOn_sSup_isLeast (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u)
    (E : Set {s // IsNash u s}) :
    IsLeast {s | IsNash u s ∧ s ∈ upperBounds (Subtype.val '' E)}
      ((nashCompleteLatticeOn hq hs hsc).sSup E).1 :=
  (nash_isLeast_upperBounds_complete hq hs hsc (Subtype.val '' E)
    (by rintro _ ⟨e, -, rfl⟩; exact e.2)).choose_spec

/-- The infimum of `E` in `nashCompleteLatticeOn` is the greatest equilibrium below `E`. -/
theorem nashCompleteLatticeOn_sInf_isGreatest (hq : ∀ i, QuasiSupermodular (ownPayoff u i))
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) (hsc : HasSubcompleteBR u)
    (E : Set {s // IsNash u s}) :
    IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds (Subtype.val '' E)}
      ((nashCompleteLatticeOn hq hs hsc).sInf E).1 := by
  let _ : CompleteLattice {s // IsNash u s} := nashCompleteLatticeOn hq hs hsc
  have h := isGLB_sInf E
  refine ⟨⟨(sInf E).2, ?_⟩, fun s ⟨hs, hlb⟩ => ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact h.1 he
  · exact h.2 (show (⟨s, hs⟩ : {s // IsNash u s}) ∈ lowerBounds E from
      fun e he => hlb ⟨e, he, rfl⟩)

/-- **Zhou's theorem for finite lattices**: with finite strategy sets, the Milgrom–Shannon
conditions alone make every set of pure equilibria have a least upper bound among equilibria. -/
theorem nash_isLeast_upperBounds_finite [∀ i, Finite (S i)]
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} z :=
  nash_isLeast_upperBounds_complete hq hs (hasSubcompleteBR_of_finite hq) E hE

/-- **Zhou's theorem for finite lattices, infima.** -/
theorem nash_isGreatest_lowerBounds_finite [∀ i, Finite (S i)]
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (E : Set (∀ j, S j)) (hE : ∀ e ∈ E, IsNash u e) :
    ∃ z, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} z :=
  nash_isGreatest_lowerBounds_complete hq hs (hasSubcompleteBR_of_finite hq) E hE

end Zhou

end Econ
