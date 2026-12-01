/-
# Stable and strategy-proof matching on small markets: the converse to Roth's impossibility

Roth (1982) shows that no stable matching mechanism is strategy-proof
(`Matching/StableImpossibility.lean`), and `Matching/StableImpossibilityGeneral.lean` extends the
impossibility to every market with at least three men and three women. This file shows the
threshold is exact: if one side has at most two agents, a stable strategy-proof mechanism exists.
This converse is specific to the all-acceptable, no-truncation model (with truncation and
unacceptable partners Roth–Sotomayor (1990) Thm. 4.4 already fails on `2 × 2` markets); it is not
taken from Roth (1982) or Roth–Sotomayor (1990) and is proved here.
Setting of `Matching/GaleShapley.lean`: strict preferences, everybody acceptable, and a report is a
strict ranking of the whole other side (no truncation).

Main results:
* `daMatching_women_strategyproof_of_card_le_two`: with at most two men, no woman can gain by
  misreporting under men-proposing deferred acceptance. If the men's favourite women differ, every
  man gets his favourite whatever the women report; if both men have the same favourite `w₀`, she
  gets her favourite man in every stable matching, and the reports of the other women do not
  change which matchings are stable.
* `daMatching_isMatchingStrategyProof_of_card_le_two`: hence men-proposing DA is a stable,
  strategy-proof mechanism (both sides) when there are at most two men. The bound is needed for
  this mechanism: with three men a woman can manipulate it (`daMatching_women_manipulable`; a
  brute-force search also finds manipulations with three men and two women).
* `womenDA`, `womenDA_isMatchingStrategyProof_of_card_le_two`: women-proposing DA, viewed from the
  men's side via `transposeMatching`; it is stable and strategy-proof when there are at most two
  women.
* `exists_stable_strategyproof_iff`: **a stable, strategy-proof mechanism exists iff one side has
  at most two agents.**
-/
module

public import EconLean.Matching.StableImpossibilityGeneral
public import EconLean.Matching.StableLattice

@[expose] public section

namespace Econ

open Finset Classical

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W] {um : M → W → ℝ}

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- If a ranking agrees with an injective profile except for one injective row, it is injective. -/
theorem injective_of_agree {α β : Type*} {u u' : α → β → ℝ} (hu : ∀ a, Function.Injective (u a))
    {a : α} (hsame : ∀ a', a' ≠ a → u' a' = u a') (ha : Function.Injective (u' a)) :
    ∀ a', Function.Injective (u' a') := by
  intro a'
  by_cases h : a' = a
  · subst h; exact ha
  · rw [hsame a' h]; exact hu a'

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- Nobody strictly prefers a matching to itself. -/
theorem not_wImproves_self (uw : W → M → ℝ) (μ : M → Option W) (w : W) :
    ¬ WImproves uw μ μ w := by
  rintro ⟨m', h, hlt⟩
  exact lt_irrefl _ (hlt m' h)

omit [DecidableEq W] in
/-- With at most two men, any three men are not pairwise distinct. -/
theorem eq_or_eq_of_card_le_two [DecidableEq M] (hM : Fintype.card M ≤ 2) (a b c : M) :
    a = b ∨ a = c ∨ b = c := by
  by_contra h
  push Not at h
  obtain ⟨hab, hac, hbc⟩ := h
  have h3 : ({a, b, c} : Finset M).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have := card_le_univ ({a, b, c} : Finset M)
  omega

/-- Men-proposing DA weakly beats, for every man, any matching that is stable for the reports. -/
theorem daMatching_menPrefers {uw : W → M → ℝ} (hum : ∀ m, Function.Injective (um m))
    {ν : M → Option W} (hν : IsStableMatching um uw ν) : MenPrefers um (daMatching um uw) ν :=
  fun m w h => daMatching_menOptimal hum ν hν m w h

/-- If every man has a different favourite woman `t m`, deferred acceptance gives every man his
favourite, whatever the women's preferences. -/
theorem daMatching_eq_tops {uw : W → M → ℝ} (hum : ∀ m, Function.Injective (um m)) (t : M → W)
    (ht : ∀ m x, um m x ≤ um m (t m)) (htinj : Function.Injective t) :
    daMatching um uw = fun m => some (t m) := by
  have hσ : IsStableMatching um uw (fun m => some (t m)) := by
    refine ⟨fun m₁ m₂ w h₁ h₂ => ?_, fun m x hb => ?_⟩
    · exact htinj ((Option.some_injective _ h₁).trans (Option.some_injective _ h₂).symm)
    · exact absurd (hb.1 (t m) rfl) (not_lt.2 (ht m x))
  funext m
  obtain ⟨w, hw, hle⟩ := daMatching_menOptimal hum _ hσ m (t m) rfl
  rw [hw, hum m (le_antisymm (ht m w) hle)]

section CommonTop

variable {w₀ : W} (hum : ∀ m, Function.Injective (um m)) (ht : ∀ m x, um m x ≤ um m w₀)
include hum ht

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- If all men rank `w₀` first, she is matched in every stable matching (given some man). -/
theorem exists_partner_of_commonTop {uw : W → M → ℝ} {ν : M → Option W}
    (hν : IsStableMatching um uw ν) (m₁ : M) : ∃ ms, ν ms = some w₀ := by
  by_contra hno
  push Not at hno
  refine hν.2 m₁ w₀ ⟨fun w' hw' => ?_, fun m' hm' => absurd hm' (hno m')⟩
  have hne : w' ≠ w₀ := by rintro rfl; exact hno m₁ hw'
  exact lt_of_le_of_ne (ht m₁ w') fun e => hne (hum m₁ e)

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- If all men rank `w₀` first, in every stable matching she gets her favourite man. -/
theorem partner_best_of_commonTop {uw : W → M → ℝ} {ν : M → Option W}
    (hν : IsStableMatching um uw ν) {ms : M} (hms : ν ms = some w₀) (m : M) :
    uw w₀ m ≤ uw w₀ ms := by
  by_contra hlt
  push Not at hlt
  refine hν.2 m w₀ ⟨fun w' hw' => ?_, fun m' hm' => by rw [hν.1 _ _ _ hm' hms]; exact hlt⟩
  have hne : w' ≠ w₀ := by
    rintro rfl
    rw [hν.1 _ _ _ hw' hms] at hlt; exact lt_irrefl _ hlt
  exact lt_of_le_of_ne (ht m w') fun e => hne (hum m e)

omit [Fintype W] in
/-- With at most two men, both ranking `w₀` first, changing the ranking of a woman `w ≠ w₀`
does not destroy stability. -/
theorem isStable_of_change_of_commonTop [DecidableEq M] (hM : Fintype.card M ≤ 2)
    {uw uw' : W → M → ℝ} {w : W} (hw : w ≠ w₀) (hsame : ∀ x, x ≠ w → uw' x = uw x)
    {ν : M → Option W} (hν : IsStableMatching um uw ν) : IsStableMatching um uw' ν := by
  refine ⟨hν.1, fun m x hb => ?_⟩
  by_cases hx : x = w
  · subst hx
    obtain ⟨ms, hms⟩ := exists_partner_of_commonTop hum ht hν m
    have hmms : m ≠ ms := by
      rintro rfl
      exact absurd (hb.1 w₀ hms) (not_lt.2 (ht m x))
    have hnone : ∀ m', ν m' ≠ some x := by
      intro m' hm'
      have h1 : m' ≠ ms := by
        rintro rfl; rw [hms] at hm'; exact hw (Option.some_injective _ hm').symm
      have h2 : m' ≠ m := by rintro rfl; exact lt_irrefl _ (hb.1 x hm')
      rcases eq_or_eq_of_card_le_two hM m' ms m with h | h | h
      · exact h1 h
      · exact h2 h
      · exact hmms h.symm
    exact hν.2 m x ⟨hb.1, fun m' hm' => absurd hm' (hnone m')⟩
  · exact hν.2 m x ⟨hb.1, fun m' h => by have := hb.2 m' h; rwa [hsame x hx] at this⟩

end CommonTop

/-- **With at most two men, men-proposing deferred acceptance is strategy-proof for women.** -/
theorem daMatching_women_strategyproof_of_card_le_two [DecidableEq M]
    (hM : Fintype.card M ≤ 2) (um : M → W → ℝ) (uw uw' : W → M → ℝ)
    (hum : ∀ m, Function.Injective (um m)) (huw : ∀ w, Function.Injective (uw w))
    {w : W} (huw'w : Function.Injective (uw' w)) (hsame : ∀ w'', w'' ≠ w → uw' w'' = uw w'') :
    ¬ WImproves uw (daMatching um uw) (daMatching um uw') w := by
  intro hwi
  have huw' := injective_of_agree huw hsame huw'w
  have hne : (univ : Finset W).Nonempty := ⟨w, mem_univ _⟩
  choose t ht using fun m => univ.exists_max_image (um m) hne
  have ht' : ∀ m x, um m x ≤ um m (t m) := fun m x => (ht m).2 x (mem_univ _)
  by_cases hinj : Function.Injective t
  · rw [daMatching_eq_tops hum t ht' hinj, daMatching_eq_tops hum t ht' hinj] at hwi
    exact not_wImproves_self _ _ _ hwi
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨m₁, m₂, he, hne₁₂⟩ := hinj
    have hall : ∀ m x, um m x ≤ um m (t m₁) := by
      intro m x
      rcases eq_or_eq_of_card_le_two hM m m₁ m₂ with h | h | h
      · rw [h]; exact ht' m₁ x
      · rw [h, he]; exact ht' m₂ x
      · exact absurd h hne₁₂
    have hμ := daMatching_isStable (um := um) huw
    have hμ' := daMatching_isStable (um := um) huw'
    by_cases hw : w = t m₁
    · obtain ⟨ms, hms⟩ := exists_partner_of_commonTop hum hall hμ m₁
      obtain ⟨m', hm', hlt⟩ := hwi
      subst hw
      exact absurd (hlt ms hms) (not_lt.2 (partner_best_of_commonTop hum hall hμ hms m'))
    · have h1 := isStable_of_change_of_commonTop hum hall hM hw hsame hμ
      have h2 := isStable_of_change_of_commonTop hum hall hM hw
        (fun x hx => (hsame x hx).symm) hμ'
      have heq := MenPrefers_antisymm hum (daMatching_menPrefers hum h2)
        (daMatching_menPrefers hum h1)
      rw [heq] at hwi
      exact not_wImproves_self _ _ _ hwi

/-- **With at most two men, men-proposing DA is a stable and strategy-proof mechanism.** -/
theorem daMatching_isMatchingStrategyProof_of_card_le_two [DecidableEq M]
    (hM : Fintype.card M ≤ 2) : IsMatchingStrategyProof (daMatching (M := M) (W := W)) :=
  fun um uw hum huw => ⟨fun m um' hsame _ => daMatching_strategyproof um um' uw hum huw m hsame,
    fun _ uw' hsame huw'w =>
      daMatching_women_strategyproof_of_card_le_two hM um uw uw' hum huw huw'w hsame⟩

/-! ### Women-proposing deferred acceptance and the characterization -/

section Transpose

variable [DecidableEq M]

/-- The men's view of an assignment `ν : W → Option M` of men to women: `m` gets the woman
assigned to him (if any). -/
noncomputable def transposeMatching (ν : W → Option M) : M → Option W := fun m =>
  if h : ∃ w, ν w = some m then some h.choose else none

omit [Fintype M] [DecidableEq W] in
/-- For a one-to-one assignment, the transpose matches `m` to `w` iff `ν` matches `w` to `m`. -/
theorem transposeMatching_eq_some_iff {ν : W → Option M} (hν : IsMatching ν) (m : M) (w : W) :
    transposeMatching ν m = some w ↔ ν w = some m := by
  unfold transposeMatching
  split_ifs with h
  · constructor
    · intro e
      rw [← Option.some_injective _ e]; exact h.choose_spec
    · intro hw
      rw [hν _ _ _ h.choose_spec hw]
  · simp only [false_iff]
    exact fun hw => h ⟨w, hw⟩

omit [Fintype M] [DecidableEq W] in
/-- A stable matching proposed from the women's side is stable from the men's side. -/
theorem isStableMatching_transpose {uw : W → M → ℝ} {ν : W → Option M}
    (hν : IsStableMatching uw um ν) : IsStableMatching um uw (transposeMatching ν) := by
  have key := transposeMatching_eq_some_iff hν.1
  refine ⟨fun m₁ m₂ w h₁ h₂ => ?_, fun m w hb => hν.2 w m
    ⟨fun m' hm' => hb.2 m' ((key _ _).2 hm'), fun w' hw' => hb.1 w' ((key _ _).2 hw')⟩⟩
  rw [key] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some_injective _ h₂

omit [Fintype M] [DecidableEq W] in
/-- A man's gain in the transposed matchings is a gain in the original assignments. -/
theorem improves_transpose {ν ν' : W → Option M} (hν : IsMatching ν) (hν' : IsMatching ν')
    {m : M} (h : Improves um (transposeMatching ν) (transposeMatching ν') m) :
    WImproves um ν ν' m := by
  obtain ⟨w', hw', hlt⟩ := h
  exact ⟨w', (transposeMatching_eq_some_iff hν' _ _).1 hw',
    fun w hw => hlt w ((transposeMatching_eq_some_iff hν _ _).2 hw)⟩

omit [Fintype M] [DecidableEq W] in
/-- A woman's gain in the transposed matchings is a gain in the original assignments. -/
theorem wImproves_transpose {uw : W → M → ℝ} {ν ν' : W → Option M} (hν : IsMatching ν)
    (hν' : IsMatching ν') {w : W}
    (h : WImproves uw (transposeMatching ν) (transposeMatching ν') w) :
    Improves uw ν ν' w := by
  obtain ⟨m', hm', hlt⟩ := h
  exact ⟨m', (transposeMatching_eq_some_iff hν' _ _).1 hm',
    fun m hm => hlt m ((transposeMatching_eq_some_iff hν _ _).2 hm)⟩

/-- **Women-proposing deferred acceptance**, as a matching of men to women. -/
noncomputable def womenDA (um : M → W → ℝ) (uw : W → M → ℝ) : M → Option W :=
  transposeMatching (daMatching uw um)

omit [DecidableEq W] in
/-- Women-proposing DA is a stable mechanism. -/
theorem isStableMatchingMechanism_womenDA :
    IsStableMatchingMechanism (womenDA (M := M) (W := W)) :=
  fun _ _ hum _ => isStableMatching_transpose (daMatching_isStable hum)

/-- **With at most two women, women-proposing DA is stable and strategy-proof** (for women by
Dubins–Freedman, for men by `daMatching_women_strategyproof_of_card_le_two` with the sides
swapped). -/
theorem womenDA_isMatchingStrategyProof_of_card_le_two (hW : Fintype.card W ≤ 2) :
    IsMatchingStrategyProof (womenDA (M := M) (W := W)) := by
  intro um uw hum huw
  refine ⟨fun m um' hsame hm h => ?_, fun w uw' hsame hw h => ?_⟩
  · have hum' := injective_of_agree hum hsame hm
    exact daMatching_women_strategyproof_of_card_le_two hW uw um um' huw hum hm hsame
      (improves_transpose (daMatching_isStable hum).1 (daMatching_isStable hum').1 h)
  · have huw' := injective_of_agree huw hsame hw
    exact daMatching_strategyproof uw uw' um huw hum w hsame
      (wImproves_transpose (daMatching_isStable hum).1 (daMatching_isStable hum).1 h)

/-- **Roth's impossibility is sharp**: a stable matching mechanism that is strategy-proof for
both sides exists if and only if there are at most two men or at most two women (strict
preferences, everybody acceptable, reports are strict rankings). -/
theorem exists_stable_strategyproof_iff :
    (∃ Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W,
      IsStableMatchingMechanism Φ ∧ IsMatchingStrategyProof Φ) ↔
      Fintype.card M ≤ 2 ∨ Fintype.card W ≤ 2 := by
  constructor
  · rintro ⟨Φ, hs, hsp⟩
    by_contra h
    push Not at h
    exact not_stable_strategyproof_of_card h.1 h.2 Φ hs hsp
  · rintro (h | h)
    · exact ⟨daMatching, isStableMatchingMechanism_daMatching,
        daMatching_isMatchingStrategyProof_of_card_le_two h⟩
    · exact ⟨womenDA, isStableMatchingMechanism_womenDA,
        womenDA_isMatchingStrategyProof_of_card_le_two h⟩

end Transpose

/-- Non-vacuity, positive side: with two men and five women a stable strategy-proof mechanism
exists. -/
example : ∃ Φ : (Fin 2 → Fin 5 → ℝ) → (Fin 5 → Fin 2 → ℝ) → Fin 2 → Option (Fin 5),
    IsStableMatchingMechanism Φ ∧ IsMatchingStrategyProof Φ :=
  exists_stable_strategyproof_iff.2 (Or.inl (by simp))

/-- Non-vacuity, negative side: with three men and three women none exists. -/
example : ¬ ∃ Φ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Option (Fin 3),
    IsStableMatchingMechanism Φ ∧ IsMatchingStrategyProof Φ := by
  rw [exists_stable_strategyproof_iff]; simp

end Econ
