/-
# Marriage markets with unacceptable partners

Gale and Shapley (1962); Roth and Sotomayor (1990), Ch. 2 (Def. 2.1–2.3, Thm. 2.8, Thm. 2.22)
and Ch. 4 (truncation strategies); McVitie and Wilson (1970) and Gale and Sotomayor (1985) for the
rural hospitals theorem; Roth and Rothblum (1999) for truncation. `Matching/GaleShapley.lean` and
its sequels assume everybody is acceptable; here agents may prefer staying single. Preferences
are utilities `um m : W → ℝ`, `uw w : M → ℝ`, strict over acceptable partners, and staying
single has utility `0`: `w` is **acceptable** to `m` iff `0 < um m w` (a partner worth exactly
`0`, a tie with staying single, counts as unacceptable; all unacceptable partners may tie).

* `AccBlocking`, `IsAccStable` (Roth–Sotomayor Def. 2.3): a matching is stable if it is
  individually rational (every matched agent finds the partner acceptable) and no pair of
  mutually acceptable agents prefer each other to their assignments (an unmatched agent's
  assignment is worth `0`). `isAccStable_iff_of_pos`: when everybody is acceptable this is
  `IsStableMatching` of `Matching/GaleShapley`.
* The bridge to matching with contracts (`Matching/Contracts`): contracts are the mutually
  acceptable pairs (`AccPair`), each side chooses by unit demand with its strict ranking
  (`accD`, `accH`). `isStableAlloc_accToAlloc` and `isAccStable_accOfAlloc`: the maps send
  stable matchings to Hatfield–Milgrom stable allocations and back.
* `exists_isAccStable` (**Gale–Shapley**, Roth–Sotomayor Thm. 2.8 with unacceptable partners): a
  stable matching exists.
* `accStable_rural` (**rural hospitals theorem**, Roth–Sotomayor Thm. 2.22; McVitie–Wilson
  1970): the same men and the same women are matched in every stable matching.
* `rothTrunc_stable`, `rothTrunc_manipulates` (an instance of the truncation strategies of
  Roth–Sotomayor Ch. 4 and Roth–Rothblum 1999): in Roth's `3 × 3` market of
  `Matching/StableImpossibility`, where men-proposing deferred acceptance (on the true market,
  where everybody is acceptable) gives woman `0` her second choice, if she reports only her first
  choice as acceptable then the unique stable matching of the reported market gives her that
  first choice. Hence every stable mechanism (`IsAccStableMechanism`) that returns the
  men-optimal matching at the true profile is manipulated by this truncation.
* `accToAlloc_accOfAlloc`, `accOfAlloc_accToAlloc`: the two maps of the bridge are inverse on
  stable objects.

Not formalized: the deferred acceptance algorithm itself with unacceptable partners (existence is
derived from Hatfield–Milgrom's fixed-point theorem), the lattice of stable matchings with
unacceptable partners (men- and women-optimality are in `Matching/AcceptableOptimal`), and general
results on truncation strategies
(Roth–Vande Vate 1991; Roth–Rothblum 1999).
-/
module

public import EconLean.Matching.ContractsRuralAgent
public import EconLean.Matching.StableImpossibility

@[expose] public section

namespace Econ

open Function

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]

/-- `(m, w)` **blocks** `μ` in a market with unacceptable partners: they are mutually
acceptable and each strictly prefers the other to the current assignment (being single is worth
`0`, and a matched agent's current partner is acceptable when `μ` is individually rational). -/
def AccBlocking (um : M → W → ℝ) (uw : W → M → ℝ) (μ : M → Option W) (m : M) (w : W) : Prop :=
  0 < um m w ∧ 0 < uw w m ∧ (∀ w', μ m = some w' → um m w' < um m w) ∧
    ∀ m', μ m' = some w → uw w m' < uw w m

/-- A **stable matching** with unacceptable partners (Roth–Sotomayor Def. 2.3): a matching that
is individually rational and has no blocking pair. -/
def IsAccStable (um : M → W → ℝ) (uw : W → M → ℝ) (μ : M → Option W) : Prop :=
  IsMatching μ ∧ (∀ m w, μ m = some w → 0 < um m w ∧ 0 < uw w m) ∧
    ∀ m w, ¬ AccBlocking um uw μ m w

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
/-- When everybody is acceptable, stability with unacceptable partners is ordinary stability. -/
theorem isAccStable_iff_of_pos {um : M → W → ℝ} {uw : W → M → ℝ} (hum : ∀ m w, 0 < um m w)
    (huw : ∀ w m, 0 < uw w m) (μ : M → Option W) :
    IsAccStable um uw μ ↔ IsStableMatching um uw μ := by
  refine ⟨fun h => ⟨h.1, fun m w hb => h.2.2 m w ⟨hum m w, huw w m, hb.1, hb.2⟩⟩,
    fun h => ⟨h.1, fun m w _ => ⟨hum m w, huw w m⟩, fun m w hb => h.2 m w ⟨hb.2.2.1, hb.2.2.2⟩⟩⟩

/-! ### The bridge to matching with contracts -/

/-- The number of alternatives `f` ranks strictly below `a`: a natural-number rank. -/
noncomputable def lowerCard {α : Type*} (f : α → ℝ) (a : α) : ℕ := {b | f b < f a}.ncard

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
/-- The rank orders alternatives as `f` does. -/
theorem lowerCard_le_iff {α : Type*} [Finite α] {f : α → ℝ} {a b : α} :
    lowerCard f a ≤ lowerCard f b ↔ f a ≤ f b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hss : {c | f c < f b} ⊂ {c | f c < f a} :=
      ⟨fun c hc => lt_trans hc hlt, fun hsub => lt_irrefl (f b) (hsub hlt)⟩
    exact absurd h (not_le.2 (Set.ncard_lt_ncard hss (Set.toFinite _)))
  · intro h
    exact Set.ncard_le_ncard (fun c hc => lt_of_lt_of_le hc h) (Set.toFinite _)

/-- Contracts: the mutually acceptable pairs. -/
abbrev AccPair (um : M → W → ℝ) (uw : W → M → ℝ) : Type _ :=
  {p : M × W // 0 < um p.1 p.2 ∧ 0 < uw p.2 p.1}

/-- The men's side: each man keeps his best offered contract (unit demand). -/
noncomputable def accD (um : M → W → ℝ) (uw : W → M → ℝ) : ChoiceFn (AccPair um uw) :=
  ChoiceFn.unitDemand (fun x => x.1.1) fun x => lowerCard (um x.1.1) x.1.2

/-- The women's side: each woman keeps her best offered contract (unit demand). -/
noncomputable def accH (um : M → W → ℝ) (uw : W → M → ℝ) : ChoiceFn (AccPair um uw) :=
  ChoiceFn.unitDemand (fun x => x.1.2) fun x => lowerCard (uw x.1.2) x.1.1

variable {um : M → W → ℝ} {uw : W → M → ℝ}

omit [Fintype M] [DecidableEq M] [DecidableEq W] in
theorem mem_accD_C {Y : Set (AccPair um uw)} {x : AccPair um uw} :
    x ∈ (accD um uw).C Y ↔ x ∈ Y ∧ ∀ y ∈ Y, y.1.1 = x.1.1 → um x.1.1 y.1.2 ≤ um x.1.1 x.1.2 := by
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun y hy hyo => ?_⟩
  · have := h y hy hyo
    simp only at this hyo
    rw [hyo] at this
    exact lowerCard_le_iff.1 this
  · show lowerCard (um y.1.1) y.1.2 ≤ lowerCard (um x.1.1) x.1.2
    simp only at hyo
    rw [hyo]
    exact lowerCard_le_iff.2 (h y hy hyo)

omit [Fintype W] [DecidableEq M] [DecidableEq W] in
theorem mem_accH_C {Y : Set (AccPair um uw)} {x : AccPair um uw} :
    x ∈ (accH um uw).C Y ↔ x ∈ Y ∧ ∀ y ∈ Y, y.1.2 = x.1.2 → uw x.1.2 y.1.1 ≤ uw x.1.2 x.1.1 := by
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun y hy hyo => ?_⟩
  · have := h y hy hyo
    simp only at this hyo
    rw [hyo] at this
    exact lowerCard_le_iff.1 this
  · show lowerCard (uw y.1.2) y.1.1 ≤ lowerCard (uw x.1.2) x.1.1
    simp only at hyo
    rw [hyo]
    exact lowerCard_le_iff.2 (h y hy hyo)

omit [DecidableEq M] [DecidableEq W] in
theorem accD_spec (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) :
    (accD um uw).Substitutes ∧ (accD um uw).IRC ∧ (accD um uw).LADFor fun x => x.1.1 := by
  refine ⟨ChoiceFn.unitDemand_substitutes _ _, ChoiceFn.unitDemand_irc _ _,
    ChoiceFn.unitDemand_ladFor _ _ fun x y ho hr => ?_⟩
  rw [ho] at hr
  have e : um y.1.1 x.1.2 = um y.1.1 y.1.2 :=
    le_antisymm (lowerCard_le_iff.1 hr.le) (lowerCard_le_iff.1 hr.ge)
  have hx : 0 < um y.1.1 x.1.2 := ho ▸ x.2.1
  exact Subtype.ext (Prod.ext ho (hum _ hx y.2.1 e))

omit [DecidableEq M] [DecidableEq W] in
theorem accH_spec (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    (accH um uw).Substitutes ∧ (accH um uw).IRC ∧ (accH um uw).LADFor fun x => x.1.2 := by
  refine ⟨ChoiceFn.unitDemand_substitutes _ _, ChoiceFn.unitDemand_irc _ _,
    ChoiceFn.unitDemand_ladFor _ _ fun x y ho hr => ?_⟩
  rw [ho] at hr
  have e : uw y.1.2 x.1.1 = uw y.1.2 y.1.1 :=
    le_antisymm (lowerCard_le_iff.1 hr.le) (lowerCard_le_iff.1 hr.ge)
  have hx : 0 < uw y.1.2 x.1.1 := ho ▸ x.2.2
  exact Subtype.ext (Prod.ext (huw _ hx y.2.2 e) ho)

/-- The contracts signed in a matching. -/
def accToAlloc (um : M → W → ℝ) (uw : W → M → ℝ) (μ : M → Option W) : Set (AccPair um uw) :=
  {x | μ x.1.1 = some x.1.2}

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
/-- The matching read off an allocation: each man takes the woman of one of his contracts. -/
noncomputable def accOfAlloc (Y : Set (AccPair um uw)) : M → Option W := fun m =>
  @dite _ (∃ x ∈ Y, x.1.1 = m) (Classical.propDecidable _) (fun h => some (Classical.choose h).1.2)
    fun _ => none

omit [DecidableEq M] [DecidableEq W] in
/-- A stable matching gives a stable allocation. -/
theorem isStableAlloc_accToAlloc
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ : M → Option W} (h : IsAccStable um uw μ) :
    IsStableAlloc (accD um uw) (accH um uw) (accToAlloc um uw μ) := by
  refine ⟨?_, ?_, fun Z hZne hdisj hD hH => ?_⟩
  · ext x
    refine ⟨fun hx => (accD um uw).sub _ hx, fun hx => mem_accD_C.2 ⟨hx, fun y hy hyo => ?_⟩⟩
    have hy' : μ x.1.1 = some y.1.2 := hyo ▸ hy
    rw [Option.some.inj (hy'.symm.trans hx)]
  · ext x
    refine ⟨fun hx => (accH um uw).sub _ hx, fun hx => mem_accH_C.2 ⟨hx, fun y hy hyo => ?_⟩⟩
    have hy' : μ y.1.1 = some x.1.2 := hyo ▸ hy
    rw [h.1 _ _ _ hy' hx]
  · obtain ⟨z, hz⟩ := hZne
    have hzY : z ∉ accToAlloc um uw μ := Set.disjoint_left.1 hdisj hz
    refine h.2.2 z.1.1 z.1.2 ⟨z.2.1, z.2.2, fun w' hw' => ?_, fun m' hm' => ?_⟩
    · let y : AccPair um uw := ⟨(z.1.1, w'), h.2.1 _ _ hw'⟩
      have hle := (mem_accD_C.1 (hD hz)).2 y (Or.inl hw') rfl
      refine lt_of_le_of_ne hle fun heq => hzY ?_
      show μ z.1.1 = some z.1.2
      rw [← hum _ (h.2.1 _ _ hw').1 z.2.1 heq]
      exact hw'
    · let y : AccPair um uw := ⟨(m', z.1.2), h.2.1 _ _ hm'⟩
      have hle := (mem_accH_C.1 (hH hz)).2 y (Or.inl hm') rfl
      refine lt_of_le_of_ne hle fun heq => hzY ?_
      show μ z.1.1 = some z.1.2
      rw [← huw _ (h.2.1 _ _ hm').2 z.2.2 heq]
      exact hm'

omit [Fintype M] [DecidableEq M] [DecidableEq W] in
theorem accAlloc_eq_of_fst_eq
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) {Y : Set (AccPair um uw)}
    (hY : IsStableAlloc (accD um uw) (accH um uw) Y) {x y : AccPair um uw} (hx : x ∈ Y)
    (hy : y ∈ Y) (h : x.1.1 = y.1.1) : x = y := by
  have hx' : x ∈ (accD um uw).C Y := hY.1.symm ▸ hx
  have hy' : y ∈ (accD um uw).C Y := hY.1.symm ▸ hy
  have h1 := (mem_accD_C.1 hx').2 y hy h.symm
  have h2 := (mem_accD_C.1 hy').2 x hx h
  rw [← h] at h2
  have hy0 : 0 < um x.1.1 y.1.2 := h ▸ y.2.1
  exact Subtype.ext (Prod.ext h (hum _ x.2.1 hy0 (le_antisymm h2 h1)))

omit [Fintype W] [DecidableEq M] [DecidableEq W] in
theorem accAlloc_eq_of_snd_eq
    (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) {Y : Set (AccPair um uw)}
    (hY : IsStableAlloc (accD um uw) (accH um uw) Y) {x y : AccPair um uw} (hx : x ∈ Y)
    (hy : y ∈ Y) (h : x.1.2 = y.1.2) : x = y := by
  have hx' : x ∈ (accH um uw).C Y := hY.2.1.symm ▸ hx
  have hy' : y ∈ (accH um uw).C Y := hY.2.1.symm ▸ hy
  have h1 := (mem_accH_C.1 hx').2 y hy h.symm
  have h2 := (mem_accH_C.1 hy').2 x hx h
  rw [← h] at h2
  have hy0 : 0 < uw x.1.2 y.1.1 := h ▸ y.2.2
  exact Subtype.ext (Prod.ext (huw _ x.2.2 hy0 (le_antisymm h2 h1)) h)

omit [DecidableEq M] [DecidableEq W] in
theorem accOfAlloc_eq_some_iff
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) {Y : Set (AccPair um uw)}
    (hY : IsStableAlloc (accD um uw) (accH um uw) Y) {m : M} {w : W} :
    accOfAlloc Y m = some w ↔ ∃ x ∈ Y, x.1.1 = m ∧ x.1.2 = w := by
  unfold accOfAlloc
  split_ifs with h
  · obtain ⟨hx, hxm⟩ := Classical.choose_spec h
    refine ⟨fun e => ⟨_, hx, hxm, Option.some.inj e⟩, fun ⟨y, hy, hym, hyw⟩ => ?_⟩
    rw [accAlloc_eq_of_fst_eq hum hY hx hy (hxm.trans hym.symm), hyw]
  · simp only [false_iff]
    rintro ⟨y, hy, hym, -⟩
    exact h ⟨y, hy, hym⟩

omit [DecidableEq M] [DecidableEq W] in
/-- A stable allocation gives a stable matching. -/
theorem isAccStable_accOfAlloc
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {Y : Set (AccPair um uw)} (hY : IsStableAlloc (accD um uw) (accH um uw) Y) :
    IsAccStable um uw (accOfAlloc Y) := by
  have key := fun {m : M} {w : W} => accOfAlloc_eq_some_iff (m := m) (w := w) hum hY
  refine ⟨fun m₁ m₂ w h₁ h₂ => ?_, fun m w hmw => ?_, ?_⟩
  · obtain ⟨x₁, hx₁, rfl, hw₁⟩ := key.1 h₁
    obtain ⟨x₂, hx₂, rfl, hw₂⟩ := key.1 h₂
    rw [accAlloc_eq_of_snd_eq huw hY hx₁ hx₂ (hw₁.trans hw₂.symm)]
  · obtain ⟨x, -, rfl, rfl⟩ := key.1 hmw
    exact x.2
  · rintro m w ⟨hm, hw, hbm, hbw⟩
    let z : AccPair um uw := ⟨(m, w), hm, hw⟩
    have hzY : z ∉ Y := fun hz => lt_irrefl _ (hbm w (key.2 ⟨z, hz, rfl, rfl⟩))
    refine hY.2.2 {z} (Set.singleton_nonempty z) (Set.disjoint_singleton_left.2 hzY)
      (Set.singleton_subset_iff.2 (mem_accD_C.2 ⟨Or.inr rfl, fun y hy hyo => ?_⟩))
      (Set.singleton_subset_iff.2 (mem_accH_C.2 ⟨Or.inr rfl, fun y hy hyo => ?_⟩))
    · rcases hy with hy | hy
      · exact (hbm y.1.2 (key.2 ⟨y, hy, hyo, rfl⟩)).le
      · rw [Set.mem_singleton_iff.1 hy]
    · rcases hy with hy | hy
      · exact (hbw y.1.1 (key.2 ⟨y, hy, rfl, hyo⟩)).le
      · rw [Set.mem_singleton_iff.1 hy]

omit [DecidableEq M] [DecidableEq W] in
/-- The two maps are inverse on stable objects: allocation → matching → allocation. -/
theorem accToAlloc_accOfAlloc (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {Y : Set (AccPair um uw)} (hY : IsStableAlloc (accD um uw) (accH um uw) Y) :
    accToAlloc um uw (accOfAlloc Y) = Y := by
  ext x
  refine ⟨fun hx => ?_, fun hx => (accOfAlloc_eq_some_iff hum hY).2 ⟨x, hx, rfl, rfl⟩⟩
  obtain ⟨y, hy, hym, hyw⟩ := (accOfAlloc_eq_some_iff hum hY).1 hx
  rwa [← Subtype.ext (Prod.ext hym hyw)]

omit [DecidableEq M] [DecidableEq W] in
/-- The two maps are inverse on stable objects: matching → allocation → matching. -/
theorem accOfAlloc_accToAlloc (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) {μ : M → Option W}
    (h : IsAccStable um uw μ) : accOfAlloc (accToAlloc um uw μ) = μ := by
  funext m
  have hY := isStableAlloc_accToAlloc hum huw h
  cases hμ : μ m with
  | none =>
    cases hν : accOfAlloc (accToAlloc um uw μ) m with
    | none => rfl
    | some w =>
      obtain ⟨x, hx, rfl, -⟩ := (accOfAlloc_eq_some_iff hum hY).1 hν
      exact absurd (hx.symm.trans hμ) (by simp)
  | some w => exact (accOfAlloc_eq_some_iff hum hY).2 ⟨⟨(m, w), h.2.1 _ _ hμ⟩, hμ, rfl, rfl⟩

omit [DecidableEq M] [DecidableEq W] in
/-- **Existence of a stable matching with unacceptable partners** (Gale–Shapley 1962;
Roth–Sotomayor Thm. 2.8): with strict preferences, a stable matching exists. -/
theorem exists_isAccStable
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ := by
  obtain ⟨sD, iD, -⟩ := accD_spec (uw := uw) hum
  obtain ⟨sH, iH, -⟩ := accH_spec (um := um) huw
  obtain ⟨Y, hY⟩ := stable_exists sD sH iD iH
  exact ⟨accOfAlloc Y, isAccStable_accOfAlloc hum huw hY⟩

/-- **Rural hospitals theorem** for marriage markets with unacceptable partners
(Roth–Sotomayor Thm. 2.22; McVitie–Wilson 1970): with strict preferences, the same men and the
same women are matched in every stable matching. -/
theorem accStable_rural
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ ν : M → Option W} (hμ : IsAccStable um uw μ) (hν : IsAccStable um uw ν) :
    (∀ m, (∃ w, μ m = some w) ↔ ∃ w, ν m = some w) ∧
      ∀ w, (∃ m, μ m = some w) ↔ ∃ m, ν m = some w := by
  have : Fintype (AccPair um uw) := Fintype.ofFinite _
  obtain ⟨sD, iD, lD⟩ := accD_spec (uw := uw) hum
  obtain ⟨sH, iH, lH⟩ := accH_spec (um := um) huw
  obtain ⟨e₁, e₂⟩ := stable_employed_iff sD sH iD iH lD lH
    (isStableAlloc_accToAlloc hum huw hμ) (isStableAlloc_accToAlloc hum huw hν)
  have kM : ∀ ρ, IsAccStable um uw ρ → ∀ m,
      (∃ w, ρ m = some w) ↔ ∃ x ∈ accToAlloc um uw ρ, x.1.1 = m := fun ρ hρ m =>
    ⟨fun ⟨w, hw⟩ => ⟨⟨(m, w), hρ.2.1 _ _ hw⟩, hw, rfl⟩,
      fun ⟨x, hx, hxm⟩ => ⟨x.1.2, hxm ▸ hx⟩⟩
  have kW : ∀ ρ, IsAccStable um uw ρ → ∀ w,
      (∃ m, ρ m = some w) ↔ ∃ x ∈ accToAlloc um uw ρ, x.1.2 = w := fun ρ hρ w =>
    ⟨fun ⟨m, hm⟩ => ⟨⟨(m, w), hρ.2.1 _ _ hm⟩, hm, rfl⟩,
      fun ⟨x, hx, hxw⟩ => ⟨x.1.1, hxw ▸ hx⟩⟩
  exact ⟨fun m => by rw [kM μ hμ, kM ν hν]; exact e₂ m,
    fun w => by rw [kW μ hμ, kW ν hν]; exact e₁ w⟩

/-! ### Truncation in Roth's example -/

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
/-- Stability with unacceptable partners for natural-number utilities (`0` = unacceptable),
written out so that it is decidable. -/
def AccStableNat (a : M → W → ℕ) (b : W → M → ℕ) (μ : M → Option W) : Prop :=
  (∀ m₁ m₂ w, μ m₁ = some w → μ m₂ = some w → m₁ = m₂) ∧
    (∀ m w, μ m = some w → 0 < a m w ∧ 0 < b w m) ∧
    ∀ m w, ¬ (0 < a m w ∧ 0 < b w m ∧ (∀ w', μ m = some w' → a m w' < a m w) ∧
      ∀ m', μ m' = some w → b w m' < b w m)

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
theorem isAccStable_natCast_iff (a : M → W → ℕ) (b : W → M → ℕ) (μ : M → Option W) :
    IsAccStable (fun m w => (a m w : ℝ)) (fun w m => (b w m : ℝ)) μ ↔ AccStableNat a b μ := by
  simp only [IsAccStable, IsMatching, AccBlocking, AccStableNat, Nat.cast_lt, Nat.cast_pos]

instance (a b : Fin 3 → Fin 3 → ℕ) (μ : Fin 3 → Option (Fin 3)) :
    Decidable (AccStableNat a b μ) := by
  unfold AccStableNat; infer_instance

/-- A **stable mechanism** for markets with unacceptable partners: at every profile with strict
preferences over acceptable partners it returns a stable matching for the reported
preferences. -/
def IsAccStableMechanism (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W) : Prop :=
  ∀ um uw, (∀ m, Set.InjOn (um m) {w | 0 < um m w}) → (∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) →
    IsAccStable um uw (Φ um uw)

theorem natU_injOn {a : Fin 3 → Fin 3 → ℕ}
    (h : ∀ i j k, 0 < a i j → 0 < a i k → a i j = a i k → j = k) (i : Fin 3) :
    Set.InjOn (natU a i) {j | 0 < natU a i j} := fun j hj k hk e =>
  h i j k (Nat.cast_pos.1 (show (0 : ℝ) < a i j from hj))
    (Nat.cast_pos.1 (show (0 : ℝ) < a i k from hk)) (Nat.cast_injective e)

/-- Woman `0`'s **truncation** of her true ranking `0 ≻ 2 ≻ 1` in `rothWomen`: she reports only
man `0` as acceptable. -/
def rothWomenTrunc : Fin 3 → Fin 3 → ℕ := ![![3, 0, 0], ![2, 1, 3], ![3, 1, 2]]

/-- **Truncation pays** (Roth–Sotomayor Ch. 4): in Roth's market, the stable matchings under the
true preferences are the men-optimal and the women-optimal ones, and men-proposing deferred
acceptance picks the men-optimal one, matching woman `0` with man `2` (her second choice). If
woman `0` reports only man `0` acceptable, the women-optimal matching, which gives her man `0`
(her first choice), is the unique stable matching of the reported market. -/
theorem rothTrunc_stable :
    (∀ μ, IsAccStable (natU rothMen) (natU rothWomen) μ ↔ μ = rothWomenOpt ∨ μ = rothMenOpt) ∧
      daMatching (natU rothMen) (natU rothWomen) = rothMenOpt ∧ rothMenOpt 2 = some 0 ∧
      (∀ μ, IsAccStable (natU rothMen) (natU rothWomenTrunc) μ ↔ μ = rothWomenOpt) ∧
      rothWomenOpt 0 = some 0 ∧ rothWomen 0 2 < rothWomen 0 0 ∧ rothWomen 0 1 < rothWomen 0 2 := by
  refine ⟨fun μ => ?_, daMatching_rothEx, rfl, fun μ => ?_, rfl, by decide, by decide⟩
  · have hpos : ∀ (a : Fin 3 → Fin 3 → ℕ), (∀ i j, 0 < a i j) → ∀ i j, 0 < natU a i j :=
      fun a h i j => Nat.cast_pos.2 (h i j)
    rw [isAccStable_iff_of_pos (hpos _ (by decide)) (hpos _ (by decide))]
    exact (stableMatchings_rothEx μ).1
  · show IsAccStable (fun m w => (rothMen m w : ℝ)) (fun w m => (rothWomenTrunc w m : ℝ)) μ ↔ _
    rw [isAccStable_natCast_iff, eta_fin3_option μ]
    generalize μ 0 = x, μ 1 = y, μ 2 = z
    revert x y z
    decide

/-- **Truncation manipulates any stable mechanism that is men-optimal at the truth**: if a stable
mechanism returns the men-optimal matching at Roth's true profile (as men-proposing deferred
acceptance does), then woman `0` strictly gains by reporting the truncation `rothWomenTrunc`:
she gets man `0` instead of man `2`. The report is a truncation: other women's rankings are
unchanged, and the men she still finds acceptable form a top segment of her true ranking, with
the same ranks. -/
theorem rothTrunc_manipulates
    (Φ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Option (Fin 3))
    (hΦ : IsAccStableMechanism Φ) (htrue : Φ (natU rothMen) (natU rothWomen) = rothMenOpt) :
    Φ (natU rothMen) (natU rothWomen) 2 = some 0 ∧
      Φ (natU rothMen) (natU rothWomenTrunc) 0 = some 0 ∧
      natU rothWomen 0 2 < natU rothWomen 0 0 ∧
      (∀ w, w ≠ 0 → rothWomenTrunc w = rothWomen w) ∧
      ∀ m, 0 < rothWomenTrunc 0 m → rothWomenTrunc 0 m = rothWomen 0 m ∧
        ∀ m', rothWomen 0 m < rothWomen 0 m' → 0 < rothWomenTrunc 0 m' := by
  have hst := hΦ (natU rothMen) (natU rothWomenTrunc) (natU_injOn (by decide))
    (natU_injOn (by decide))
  refine ⟨by rw [htrue]; rfl, ?_, ?_, by decide, by decide⟩
  · rw [(rothTrunc_stable.2.2.2.1 _).1 hst]
    rfl
  · show (rothWomen 0 2 : ℝ) < rothWomen 0 0
    exact_mod_cast (by decide : rothWomen 0 2 < rothWomen 0 0)

end Econ
