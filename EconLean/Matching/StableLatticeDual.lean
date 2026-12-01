/-
# Conway's lattice theorem: the women's side (opposition of interests)

Knuth (1976), *Mariages stables* (attributing the result to J. H. Conway); Roth & Sotomayor
(1990), Ch. 2. Setting of `Matching/GaleShapley.lean` and `Matching/StableLattice.lean`: strict
preferences, everybody acceptable.

For two stable matchings `μ`, `ν`, the matching in which every man takes the better of his two
partners (`menJoin`) is the matching in which every woman takes the **worse** of her two partners,
and dually for `menMeet`. Order-theoretically, on stable matchings the men's order `MenPrefers`
is the reverse of the women's order `WomenPrefers` (`menPrefers_iff_womenPrefers`).

Main results:
* `woman_prefers_right_of_man_prefers_left`: if `m` strictly prefers his `μ`-partner `w` to his
  `ν`-partner, then every `ν`-partner of `w` is strictly better for `w` than `m`.
* `woman_prefers_left_of_man_prefers_right`: if `m` strictly prefers his `ν`-partner to his
  `μ`-partner `w`, then `w` has a `ν`-partner that she likes strictly less than `m`.
* `menJoin_eq_some_iff` (**men's join = women's meet**): `m` gets `w` in the men's join iff `m`
  is one of `w`'s two partners and the worse one for `w`.
* `menMeet_eq_some_iff` (**men's meet = women's join**): `m` gets `w` in the men's meet iff `m`
  is one of `w`'s two partners and the better one for `w`.
* `menPrefers_iff_womenPrefers`: for stable `μ`, `ν`, all men weakly prefer `μ` to `ν` iff all
  women weakly prefer `ν` to `μ`.
* `latEx_menJoin_womenMeet`: in the `4 × 4` example of `StableLattice`, the men's join `latTop`
  of `latNu₁` and `latNu₂` gives every woman her worse partner (here every woman has two distinct
  partners, so each strictly loses; e.g. woman `0`).
-/
module

public import EconLean.Matching.StableLattice

@[expose] public section

namespace Econ

open Finset Classical

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W] {um : M → W → ℝ}
  {uw : W → M → ℝ}

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The men's join does not depend on the order of `μ` and `ν`. -/
theorem menJoin_comm (hum : ∀ m, Function.Injective (um m)) (μ ν : M → Option W) :
    menJoin um μ ν = menJoin um ν μ := by
  funext m
  unfold menJoin
  rcases hμm : μ m with _ | a <;> rcases hνm : ν m with _ | b
  · rfl
  · rfl
  · rfl
  · dsimp only
    by_cases hab : a = b
    · subst hab; simp
    · have hne : um m a ≠ um m b := fun e => hab (hum m e)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]
      · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- Every woman weakly prefers `μ` to `ν` (and is matched under `μ` if she is under `ν`). -/
def WomenPrefers (uw : W → M → ℝ) (μ ν : M → Option W) : Prop :=
  ∀ m w, ν m = some w → ∃ m', μ m' = some w ∧ uw w m ≤ uw w m'

section Stable

variable (hum : ∀ m, Function.Injective (um m)) (huw : ∀ w, Function.Injective (uw w))
  {μ ν : M → Option W} (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν)

include huw hν in
omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- If `m` strictly prefers his `μ`-partner `w` to his `ν`-partner, `w` strictly prefers each of
her `ν`-partner (she has one) to `m` (Knuth's lemma plus uniqueness of the `ν`-partner).
Here `μ` is an arbitrary assignment; only `ν` must be stable. -/
theorem woman_prefers_right_of_man_prefers_left {m : M} {w b : W} (hμm : μ m = some w)
    (hνm : ν m = some b) (hlt : um m b < um m w) :
    (∃ m', ν m' = some w) ∧ ∀ m', ν m' = some w → uw w m < uw w m' := by
  obtain ⟨m₂, hm₂, hl⟩ := knuth_lemma huw hν hμm hνm hlt
  refine ⟨⟨m₂, hm₂⟩, fun m' hm' => ?_⟩
  rw [hν.1 _ _ _ hm' hm₂]; exact hl

include hum huw hμ hν in
/-- If `m` strictly prefers his `ν`-partner to his `μ`-partner `w`, then `w` has a `ν`-partner
whom she likes strictly less than `m` (decomposition lemma). -/
theorem woman_prefers_left_of_man_prefers_right {m : M} {w b : W} (hμm : μ m = some w)
    (hνm : ν m = some b) (hlt : um m w < um m b) :
    ∃ m', ν m' = some w ∧ uw w m' < uw w m := by
  have hm : m ∈ prefSetM um ν μ := mem_filter.2 ⟨mem_univ _, b, w, hνm, hμm, hlt⟩
  obtain ⟨w', hw', he⟩ := (stable_decomposition hum huw hν hμ).2 m hm
  rw [hμm] at he; cases he
  obtain ⟨m₁, m₂, h₁, h₂, hl⟩ := (mem_filter.1 hw').2
  rw [hμ.1 _ _ _ h₂ hμm] at hl
  exact ⟨m₁, h₁, hl⟩

include hum huw hμ hν in
/-- One direction of `menJoin_eq_some_iff`, for `m` the `μ`-partner of `w`. -/
theorem menJoin_of_worst_left {m : M} {w : W} (hμm : μ m = some w)
    (hworst : ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m ≤ uw w m') :
    menJoin um μ ν m = some w := by
  obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m w hμm
  by_cases hle : um m b ≤ um m w
  · simp only [menJoin, hμm, hb, ite_eq_left hle]
  · obtain ⟨m', hm', hl⟩ :=
      woman_prefers_left_of_man_prefers_right hum huw hμ hν hμm hb (lt_of_not_ge hle)
    exact absurd (hworst m' (Or.inr hm')) (not_le.2 hl)

include hum huw hμ hν in
/-- One direction of `menMeet_eq_some_iff`, for `m` the `μ`-partner of `w`. -/
theorem menMeet_of_best_left {m : M} {w : W} (hμm : μ m = some w)
    (hbest : ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m' ≤ uw w m) :
    menMeet um μ ν m = some w := by
  obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m w hμm
  by_cases hle : um m w ≤ um m b
  · simp only [menMeet, hμm, hb, ite_eq_left hle]
  · obtain ⟨m₂, hm₂, hl⟩ := knuth_lemma huw hν hμm hb (lt_of_not_ge hle)
    exact absurd (hbest m₂ (Or.inr hm₂)) (not_le.2 hl)

include hum huw hμ hν in
/-- **Men's join = women's meet** (Conway): in `menJoin μ ν`, man `m` gets `w` iff `m` is
`w`'s partner under `μ` or `ν` and `w` likes him no more than her other partner. -/
theorem menJoin_eq_some_iff (m : M) (w : W) :
    menJoin um μ ν m = some w ↔ (μ m = some w ∨ ν m = some w) ∧
      ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m ≤ uw w m' := by
  constructor
  · intro h
    rcases menJoin_spec h with ⟨hμm, hb⟩ | ⟨hνm, ha⟩
    · refine ⟨Or.inl hμm, fun m' hm' => ?_⟩
      rcases hm' with hm' | hm'
      · rw [hμ.1 _ _ _ hm' hμm]
      · obtain ⟨b, hb'⟩ := exists_partner_of_stable hum huw hμ hν m w hμm
        rcases (hb b hb').lt_or_eq with hlt | heq
        · exact
            ((woman_prefers_right_of_man_prefers_left huw hν hμm hb' hlt).2 m' hm').le
        · rw [hum m heq] at hb'; rw [hν.1 _ _ _ hm' hb']
    · refine ⟨Or.inr hνm, fun m' hm' => ?_⟩
      rcases hm' with hm' | hm'
      · obtain ⟨a, ha'⟩ := exists_partner_of_stable hum huw hν hμ m w hνm
        exact ((woman_prefers_right_of_man_prefers_left huw hμ hνm ha' (ha a ha')).2 m' hm').le
      · rw [hν.1 _ _ _ hm' hνm]
  · rintro ⟨hm | hm, hworst⟩
    · exact menJoin_of_worst_left hum huw hμ hν hm hworst
    · rw [menJoin_comm hum]
      exact menJoin_of_worst_left hum huw hν hμ hm fun m' h' => hworst m' h'.symm

include hum huw hμ hν in
/-- **Men's meet = women's join** (Conway): in `menMeet μ ν`, man `m` gets `w` iff `m` is
`w`'s partner under `μ` or `ν` and `w` likes him at least as much as her other partner. -/
theorem menMeet_eq_some_iff (m : M) (w : W) :
    menMeet um μ ν m = some w ↔ (μ m = some w ∨ ν m = some w) ∧
      ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m' ≤ uw w m := by
  constructor
  · intro h
    rcases menMeet_spec h with ⟨hμm, b, hb, hle⟩ | ⟨hνm, a, ha, hlt⟩
    · refine ⟨Or.inl hμm, fun m' hm' => ?_⟩
      rcases hm' with hm' | hm'
      · rw [hμ.1 _ _ _ hm' hμm]
      · rcases hle.lt_or_eq with hlt | heq
        · obtain ⟨m₁, hm₁, hl⟩ :=
            woman_prefers_left_of_man_prefers_right hum huw hμ hν hμm hb hlt
          rw [hν.1 _ _ _ hm' hm₁]; exact hl.le
        · rw [← hum m heq] at hb; rw [hν.1 _ _ _ hm' hb]
    · refine ⟨Or.inr hνm, fun m' hm' => ?_⟩
      rcases hm' with hm' | hm'
      · obtain ⟨m₁, hm₁, hl⟩ := woman_prefers_left_of_man_prefers_right hum huw hν hμ hνm ha hlt
        rw [hμ.1 _ _ _ hm' hm₁]; exact hl.le
      · rw [hν.1 _ _ _ hm' hνm]
  · rintro ⟨hm | hm, hbest⟩
    · exact menMeet_of_best_left hum huw hμ hν hm hbest
    · rw [menMeet_comm hum]
      exact menMeet_of_best_left hum huw hν hμ hm fun m' h' => hbest m' h'.symm

include hum huw hμ hν in
/-- **Opposition of interests, order form**: for stable `μ`, `ν`, every man weakly prefers `μ` to
`ν` iff every woman weakly prefers `ν` to `μ`. -/
theorem menPrefers_iff_womenPrefers : MenPrefers um μ ν ↔ WomenPrefers uw ν μ := by
  constructor
  · intro h m w hμm
    obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m w hμm
    obtain ⟨w', hw', hle⟩ := h m b hb
    rw [hμm] at hw'; cases hw'
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨m₂, hm₂, hl⟩ := knuth_lemma huw hν hμm hb hlt
      exact ⟨m₂, hm₂, hl.le⟩
    · rw [hum m heq] at hb; exact ⟨m, hb, le_rfl⟩
  · intro h m w' hνm
    obtain ⟨a, ha⟩ := exists_partner_of_stable hum huw hν hμ m w' hνm
    refine ⟨a, ha, ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨m'', hm''⟩ := ((rural_hospitals hum huw hν hμ).2 w').1 ⟨m, hνm⟩
    obtain ⟨m', hm', hle⟩ := h m'' w' hm''
    rw [hν.1 _ _ _ hm' hνm] at hle
    exact absurd hle
      (not_le.2 ((woman_prefers_right_of_man_prefers_left huw hμ hνm ha hlt).2 m'' hm''))

end Stable

/-! ### Example -/

/-- In `latEx`, the men's join `latTop = menJoin latNu₁ latNu₂` (`latEx_menJoin`) gives every
woman exactly her worse partner among `latNu₁`, `latNu₂` (checked directly, as
`menJoin_eq_some_iff` predicts). Every woman has two distinct partners in `latNu₁`, `latNu₂`,
so each strictly loses (by strictness of `latWomen`); e.g. woman `0`. -/
theorem latEx_menJoin_womenMeet :
    (∀ m w, latTop m = some w ↔ (latNu₁ m = some w ∨ latNu₂ m = some w) ∧
      ∀ m', (latNu₁ m' = some w ∨ latNu₂ m' = some w) → latWomen w m ≤ latWomen w m') ∧
    (∀ m m' w, latNu₁ m = some w → latNu₂ m' = some w → m ≠ m') ∧
    latTop 0 = some 0 ∧ latNu₂ 1 = some 0 ∧ latWomen 0 0 < latWomen 0 1 := by
  decide

end Econ
