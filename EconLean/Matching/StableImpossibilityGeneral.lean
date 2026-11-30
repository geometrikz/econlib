/-
# No stable matching mechanism is strategy-proof, on every market with ≥ 3 agents per side

Roth (1982); Roth & Sotomayor (1990), Thm. 4.4. Extends `not_stable_strategyproof` (proved in
`Matching/StableImpossibility.lean` for `3 × 3` markets) to any finite sets of men `M` and
women `W` that each contain at least three agents (given by embeddings `Fin 3 ↪ M`,
`Fin 3 ↪ W`).

Construction (`extU`): the three embedded men and women keep their rankings from the `3 × 3`
example and rank every other agent below the embedded ones; every non-embedded agent, and the
tail of every embedded agent's list, follows one fixed strict ranking (an enumeration
`Fintype.equivFin` of the other side). One such market suffices for the impossibility.
In every stable matching the embedded agents are matched among themselves
(`extU_restrict_stable`): if an embedded man were not matched to an embedded woman, some embedded
woman would also not be matched to an embedded man, and the two would block. The restriction is
then stable in the `3 × 3` market, so it is one of the two stable matchings found there, and
the deviations of `not_stable_strategyproof` work unchanged.

Main results: `not_stable_strategyproof_of_embedding`, and `not_stable_strategyproof_of_card` in
the form `3 ≤ |M|`, `3 ≤ |W|`.

Scope: the model of `Matching/GaleShapley.lean` (strict preferences, everybody acceptable). With
truncation and unacceptable partners Roth–Sotomayor Thm. 4.4 already holds with two agents per
side; in the all-acceptable model three is the threshold: with at most two agents on one side a
stable strategy-proof mechanism exists (`exists_stable_strategyproof_iff` in
`Matching/StableStrategyProofSmall.lean`).
-/
module

public import EconLean.Matching.StableImpossibility
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Econ

open Classical

section Ext

variable {A B : Type*} [Fintype B]

/-- Utilities of the extended market. An embedded agent `eA i` values an embedded partner `eB j`
at `a i j + |B|`; every other value (in particular every value of a non-embedded `x`, whatever `y`
is) is the partner's index in an enumeration of `B`, which is below `|B|`. -/
noncomputable def extU (eA : Fin 3 ↪ A) (eB : Fin 3 ↪ B) (a : Fin 3 → Fin 3 → ℕ) (x : A)
    (y : B) : ℝ :=
  if h : ∃ i, eA i = x then
    if h' : ∃ j, eB j = y then (a h.choose h'.choose : ℝ) + Fintype.card B
    else ((Fintype.equivFin B y : ℕ) : ℝ)
  else ((Fintype.equivFin B y : ℕ) : ℝ)

variable (eA : Fin 3 ↪ A) (eB : Fin 3 ↪ B) (a : Fin 3 → Fin 3 → ℕ)

theorem extU_choose_emb {C : Type*} (e : Fin 3 ↪ C) (i : Fin 3) (h : ∃ k, e k = e i) :
    h.choose = i :=
  e.injective h.choose_spec

theorem extU_emb (i j : Fin 3) : extU eA eB a (eA i) (eB j) = (a i j : ℝ) + Fintype.card B := by
  have h : ∃ k, eA k = eA i := ⟨i, rfl⟩
  have h' : ∃ k, eB k = eB j := ⟨j, rfl⟩
  simp only [extU, dite_eq_left h, dite_eq_left h', extU_choose_emb eA i h, extU_choose_emb eB j h']

theorem extU_lt_of_not_emb (x : A) (y : B) (hy : ¬ ∃ j, eB j = y) :
    extU eA eB a x y < Fintype.card B := by
  have hlt : ((Fintype.equivFin B y : ℕ) : ℝ) < Fintype.card B := by
    exact_mod_cast (Fintype.equivFin B y).isLt
  unfold extU
  split_ifs <;> exact hlt

theorem extU_lt_of_not_emb_left (x : A) (y : B) (hx : ¬ ∃ i, eA i = x) :
    extU eA eB a x y < Fintype.card B := by
  have hlt : ((Fintype.equivFin B y : ℕ) : ℝ) < Fintype.card B := by
    exact_mod_cast (Fintype.equivFin B y).isLt
  unfold extU
  rw [dite_eq_right hx]; exact hlt

/-- Extended utilities are strict whenever the table's rows are. -/
theorem extU_injective (ha : ∀ i, Function.Injective (a i)) (x : A) :
    Function.Injective (extU eA eB a x) := by
  have hfin : Function.Injective fun y : B => ((Fintype.equivFin B y : ℕ) : ℝ) :=
    fun y₁ y₂ h => by
      simp only [Nat.cast_inj] at h
      exact (Fintype.equivFin B).injective (Fin.ext h)
  by_cases hx : ∃ i, eA i = x
  · obtain ⟨i, rfl⟩ := hx
    intro y₁ y₂ h
    by_cases h₁ : ∃ j, eB j = y₁ <;> by_cases h₂ : ∃ j, eB j = y₂
    · obtain ⟨j₁, rfl⟩ := h₁; obtain ⟨j₂, rfl⟩ := h₂
      rw [extU_emb, extU_emb] at h
      have : a i j₁ = a i j₂ := by exact_mod_cast add_right_cancel h
      rw [ha i this]
    · obtain ⟨j₁, rfl⟩ := h₁
      have := extU_lt_of_not_emb eA eB a (eA i) y₂ h₂
      rw [← h, extU_emb] at this
      have : (0 : ℝ) ≤ a i j₁ := Nat.cast_nonneg _
      linarith
    · obtain ⟨j₂, rfl⟩ := h₂
      have := extU_lt_of_not_emb eA eB a (eA i) y₁ h₁
      rw [h, extU_emb] at this
      have : (0 : ℝ) ≤ a i j₂ := Nat.cast_nonneg _
      linarith
    · have h0 : ∃ k, eA k = eA i := ⟨i, rfl⟩
      simp only [extU, dite_eq_left h0, dite_eq_right h₁, dite_eq_right h₂] at h
      exact hfin h
  · intro y₁ y₂ h
    simp only [extU, dite_eq_right hx] at h
    exact hfin h

/-- Changing only row `0` of the table changes only the utilities of `eA 0`. -/
theorem extU_row {a' : Fin 3 → Fin 3 → ℕ} (hrow : ∀ i, i ≠ 0 → a' i = a i) (x : A)
    (hx : x ≠ eA 0) : extU eA eB a' x = extU eA eB a x := by
  funext y
  unfold extU
  by_cases h : ∃ i, eA i = x
  · have hne : h.choose ≠ 0 := fun h0 => hx (h.choose_spec ▸ h0 ▸ rfl)
    simp only [dite_eq_left h, hrow _ hne]
  · simp only [dite_eq_right h]

end Ext

section Restrict

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W]
  (eM : Fin 3 ↪ M) (eW : Fin 3 ↪ W) (a b : Fin 3 → Fin 3 → ℕ)

/-- **Restriction to the embedded agents.** In a stable matching of the extended market every
embedded man is matched to an embedded woman, every embedded woman's partner is an embedded
man, and the induced `3 × 3` matching is stable for the tables (no strictness of the tables is
needed). -/
theorem extU_restrict_stable {μ : M → Option W}
    (hμ : IsStableMatching (extU eM eW a) (extU eW eM b) μ) :
    ∃ ν : Fin 3 → Option (Fin 3), IsStableMatching (natU a) (natU b) ν ∧
      (∀ i j, ν i = some j ↔ μ (eM i) = some (eW j)) ∧
      ∀ m j, μ m = some (eW j) → ∃ i, m = eM i ∧ ν i = some j := by
  obtain ⟨hmat, hstab⟩ := hμ
  -- every embedded man is matched to an embedded woman
  have hall : ∀ i, ∃ j, μ (eM i) = some (eW j) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    -- some embedded woman is not matched to an embedded man
    obtain ⟨j, hj⟩ : ∃ j, ∀ i', μ (eM i') ≠ some (eW j) := by
      by_contra hcon2
      push Not at hcon2
      choose f hf using hcon2
      have hinj : Function.Injective f := fun j₁ j₂ h => by
        have := (hf j₁).symm.trans (h ▸ hf j₂)
        exact eW.injective (Option.some_injective _ this)
      obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hinj i
      exact hi j (hj ▸ hf j)
    apply hstab (eM i) (eW j)
    constructor
    · intro w' hw'
      have hw'ne : ¬ ∃ k, eW k = w' := by
        rintro ⟨k, rfl⟩; exact hi k hw'
      have := extU_lt_of_not_emb eM eW a (eM i) w' hw'ne
      rw [extU_emb]
      have : (0 : ℝ) ≤ a i j := Nat.cast_nonneg _
      linarith
    · intro m' hm'
      have hm'ne : ¬ ∃ k, eM k = m' := by
        rintro ⟨k, rfl⟩; exact hj k hm'
      have := extU_lt_of_not_emb eW eM b (eW j) m' hm'ne
      rw [extU_emb]
      have : (0 : ℝ) ≤ b j i := Nat.cast_nonneg _
      linarith
  choose g hg using hall
  have hginj : Function.Injective g := fun i₁ i₂ h =>
    eM.injective (hmat _ _ _ (hg i₁) (h ▸ hg i₂))
  have hgsurj := Finite.injective_iff_surjective.1 hginj
  -- a woman `eW j` is held only by the embedded man `eM (g⁻¹ j)`
  have hheld : ∀ m j, μ m = some (eW j) → ∃ i, m = eM i ∧ g i = j := by
    intro m j hm
    obtain ⟨i, hi⟩ := hgsurj j
    exact ⟨i, hmat _ _ _ hm (hi ▸ hg i), hi⟩
  refine ⟨fun i => some (g i), ⟨fun i₁ i₂ j h₁ h₂ => ?_, ?_⟩, fun i j => ?_, fun m j hm => ?_⟩
  · exact hginj ((Option.some_injective _ h₁).trans (Option.some_injective _ h₂).symm)
  · rintro i j ⟨hm, hw⟩
    apply hstab (eM i) (eW j)
    constructor
    · intro w' hw'
      rw [hg i] at hw'
      cases hw'
      have := hm (g i) rfl
      simp only [natU] at this
      rw [extU_emb, extU_emb]
      linarith
    · intro m' hm'
      obtain ⟨i', rfl, hi'⟩ := hheld m' j hm'
      have := hw i' (by show some (g i') = some j; rw [hi'])
      simp only [natU] at this
      rw [extU_emb, extU_emb]
      linarith
  · constructor
    · intro h; cases h; exact hg i
    · intro h
      rw [hg i] at h
      exact congrArg some (eW.injective (Option.some_injective _ h))
  · obtain ⟨i, rfl, hi⟩ := hheld m j hm
    exact ⟨i, rfl, by show some (g i) = some j; rw [hi]⟩

end Restrict

/-- **Roth (1982) on every market with at least three men and three women**: no stable
matching mechanism is strategy-proof. -/
theorem not_stable_strategyproof_of_embedding {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (eM : Fin 3 ↪ M) (eW : Fin 3 ↪ W)
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W)
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ := by
  intro hsp
  have iM := extU_injective eM eW rothMen rothMen_injective
  have iW := extU_injective eW eM rothWomen rothWomen_injective
  have iM' := extU_injective eM eW rothMen' rothMen'_injective
  have iW' := extU_injective eW eM rothWomen' rothWomen'_injective
  obtain ⟨hmen, hwomen⟩ := hsp _ _ iM iW
  obtain ⟨ν, hν, hνμ, hheld⟩ := extU_restrict_stable eM eW rothMen rothWomen (hΦ _ _ iM iW)
  rcases (stableMatchings_rothEx ν).1.1 hν with h | h
  · -- truthful outcome restricts to the women-optimal matching: man `eM 0` deviates
    obtain ⟨ν', hν', hν'μ, -⟩ := extU_restrict_stable eM eW rothMen' rothWomen (hΦ _ _ iM' iW)
    have h' := (stableMatchings_rothEx ν').2.2.1 hν'
    have h0 : Φ (extU eM eW rothMen) (extU eW eM rothWomen) (eM 0) = some (eW 0) :=
      (hνμ 0 0).1 (by rw [h]; rfl)
    have h1 : Φ (extU eM eW rothMen') (extU eW eM rothWomen) (eM 0) = some (eW 1) :=
      (hν'μ 0 1).1 (by rw [h']; rfl)
    refine hmen (eM 0) (extU eM eW rothMen') (fun m hm => extU_row eM eW rothMen
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | rfl) m hm) (iM' _) ?_
    refine ⟨eW 1, h1, fun w hw => ?_⟩
    rw [h0] at hw; cases hw
    rw [extU_emb, extU_emb]
    norm_num [rothMen]
  · -- truthful outcome restricts to the men-optimal matching: woman `eW 0` deviates
    obtain ⟨ν', hν', hν'μ, -⟩ := extU_restrict_stable eM eW rothMen rothWomen' (hΦ _ _ iM iW')
    have h' := (stableMatchings_rothEx ν').2.1.1 hν'
    have h1 : Φ (extU eM eW rothMen) (extU eW eM rothWomen') (eM 0) = some (eW 0) :=
      (hν'μ 0 0).1 (by rw [h']; rfl)
    refine hwomen (eW 0) (extU eW eM rothWomen') (fun w hw => extU_row eW eM rothWomen
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | rfl) w hw) (iW' _) ?_
    refine ⟨eM 0, h1, fun m hm => ?_⟩
    obtain ⟨i, rfl, hi⟩ := hheld m 0 hm
    rw [h] at hi
    have hi2 : i = 2 := by
      revert hi; fin_cases i <;> simp [rothMenOpt]
    subst hi2
    rw [extU_emb, extU_emb]
    norm_num [rothWomen]

/-- **Roth (1982)**, in cardinality form: on any finite market with at least three men and at
least three women, no stable matching mechanism is strategy-proof. -/
theorem not_stable_strategyproof_of_card {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (hM : 3 ≤ Fintype.card M) (hW : 3 ≤ Fintype.card W)
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W)
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ :=
  not_stable_strategyproof_of_embedding
    ((Fin.castLEEmb hM).trans (Fintype.equivFin M).symm.toEmbedding)
    ((Fin.castLEEmb hW).trans (Fintype.equivFin W).symm.toEmbedding) Φ hΦ

end Econ
