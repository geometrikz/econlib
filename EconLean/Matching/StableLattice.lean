/-
# The lattice of stable matchings (Conway; Knuth 1976)

Knuth (1976), *Mariages stables* (attributing the result to J. H. Conway); Roth & Sotomayor
(1990), Ch. 2 (Conway's lattice theorem and the decomposition lemma). Setting of
`Matching/GaleShapley.lean`: strict preferences, everybody acceptable, being unmatched is worst.

Given two stable matchings `μ` and `ν`, let every man pick the better (`menJoin`) or the worse
(`menMeet`) of his two partners.

Main results:
* `knuth_lemma`: if a man strictly prefers his `μ`-partner `w` to his `ν`-partner, then `w`
  strictly prefers her `ν`-partner to him (opposition of interests along two stable matchings).
* `stable_decomposition` (Roth–Sotomayor's decomposition lemma): the men who strictly prefer
  `μ` to `ν` are mapped by **both** `μ` and `ν` onto the women who strictly prefer `ν` to `μ`.
* `menJoin_isStable`, `menMeet_isStable` (**Conway**): both are stable matchings.
* `menJoin_ge_left`, `menJoin_ge_right`, `menJoin_le`, `menMeet_le_left`,
  `menMeet_le_right`, `le_menMeet`: in the men's (weak, pointwise) order `MenPrefers`,
  `menJoin μ ν` is the least upper bound and `menMeet μ ν` the greatest lower bound of `μ` and
  `ν`; so the stable matchings
  form a lattice under the men's order (`MenPrefers_antisymm`: a partial order on matchings).
  The six bound lemmas need no stability (they hold for all `M → Option W`); that the bounds
  are taken **inside** the set of stable matchings is `menJoin_isStable` / `menMeet_isStable`.
  The dual half of Conway's theorem (the men's join is the women's meet) is in
  `Matching/StableLatticeDual.lean`. Not formalized: unacceptable partners (everybody is
  acceptable here).
* `latEx_*`: a `4 × 4` market (two independent `2 × 2` blocks, each with a men-optimal and a
  women-optimal matching) with exactly four stable matchings, in which the meet of two stable
  matchings is a **third** stable matching, different from both (`latEx_stable_iff_four`,
  `latEx_menMeet`; the join is a fourth one, `latEx_menJoin`).
-/
module

public import EconLean.Matching.RuralHospitals
public import EconLean.Matching.StableImpossibility
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Econ

open Finset Classical

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W]

/-- Every man weakly prefers `μ` to `ν` (and is matched under `μ` if he is under `ν`). -/
def MenPrefers (um : M → W → ℝ) (μ ν : M → Option W) : Prop :=
  ∀ m w, ν m = some w → ∃ w', μ m = some w' ∧ um m w ≤ um m w'

/-- **Men's join**: every man takes the better of his two partners. -/
noncomputable def menJoin (um : M → W → ℝ) (μ ν : M → Option W) : M → Option W := fun m =>
  match μ m, ν m with
  | some a, some b => if um m b ≤ um m a then some a else some b
  | some a, none => some a
  | none, b => b

/-- **Men's meet**: every man takes the worse of his two partners. A man unmatched in one of the
two gets `none`; for two stable matchings this never splits a man's partners, since both match
the same men (`exists_partner_of_stable`). -/
noncomputable def menMeet (um : M → W → ℝ) (μ ν : M → Option W) : M → Option W := fun m =>
  match μ m, ν m with
  | some a, some b => if um m a ≤ um m b then some a else some b
  | _, _ => none

variable {um : M → W → ℝ} {uw : W → M → ℝ}

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- **Knuth's lemma**: if `ν` is stable and `m` strictly prefers `w` to his `ν`-assignment
(or is unmatched under `ν`), then `w` is matched under `ν` to a man she strictly prefers to `m`.
(Typically `w` is `m`'s partner in another matching `μ`; `μ` need not be stable.) -/
theorem knuth_lemma_gen (huw : ∀ w, Function.Injective (uw w)) {ν : M → Option W}
    (hν : IsStableMatching um uw ν) {m : M} {w : W}
    (hlt : ∀ w', ν m = some w' → um m w' < um m w) :
    ∃ m₂, ν m₂ = some w ∧ uw w m < uw w m₂ := by
  by_contra h
  push Not at h
  refine hν.2 m w ⟨hlt, fun m' hm' => ?_⟩
  rcases (h m' hm').lt_or_eq with hl | he
  · exact hl
  · have := huw w he; subst this
    exact absurd (hlt w hm') (lt_irrefl _)

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- **Knuth's lemma**, two-matching form: if `m` strictly prefers his `μ`-partner `w` to his
`ν`-partner `w'` and `ν` is stable, then `w` is matched under `ν` to a man she strictly prefers
to `m`. -/
theorem knuth_lemma (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hν : IsStableMatching um uw ν) {m : M} {w w' : W} (_hμm : μ m = some w)
    (hνm : ν m = some w') (hlt : um m w' < um m w) :
    ∃ m₂, ν m₂ = some w ∧ uw w m < uw w m₂ :=
  knuth_lemma_gen huw hν fun w'' h => by rw [hνm] at h; cases h; exact hlt

variable (um uw) in
/-- Men who strictly prefer their `μ`-partner to their `ν`-partner. -/
noncomputable def prefSetM (μ ν : M → Option W) : Finset M :=
  univ.filter fun m => ∃ w w', μ m = some w ∧ ν m = some w' ∧ um m w' < um m w

variable (um uw) in
/-- Women who strictly prefer their `ν`-partner to their `μ`-partner. -/
noncomputable def prefSetW (μ ν : M → Option W) : Finset W :=
  univ.filter fun w => ∃ m₁ m₂, μ m₁ = some w ∧ ν m₂ = some w ∧ uw w m₁ < uw w m₂

section Stable

variable (hum : ∀ m, Function.Injective (um m)) (huw : ∀ w, Function.Injective (uw w))
  {μ ν : M → Option W} (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν)
include hum huw hμ hν

omit hum hμ in
theorem prefSetM_maps (m : M) (hm : m ∈ prefSetM um μ ν) :
    ∃ w, μ m = some w ∧ w ∈ prefSetW uw μ ν := by
  obtain ⟨w, w', hμm, hνm, hlt⟩ := (mem_filter.1 hm).2
  obtain ⟨m₂, hm₂, hl⟩ := knuth_lemma huw hν hμm hνm hlt
  exact ⟨w, hμm, mem_filter.2 ⟨mem_univ _, m, m₂, hμm, hm₂, hl⟩⟩

theorem prefSetW_back (w : W) (hw : w ∈ prefSetW uw μ ν) :
    ∃ m ∈ prefSetM um μ ν, ν m = some w := by
  obtain ⟨m₁, m₂, hm₁, hm₂, hlt⟩ := (mem_filter.1 hw).2
  have hs : (μ m₂).isSome := ((rural_hospitals hum huw hμ hν).1 m₂).2 (by simp [hm₂])
  obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨m₂, mem_filter.2 ⟨mem_univ _, w₂, w, hw₂, hm₂, ?_⟩, hm₂⟩
  rcases lt_trichotomy (um m₂ w) (um m₂ w₂) with h | h | h
  · exact h
  · have := hum m₂ h; subst this
    have := hμ.1 _ _ _ hm₁ hw₂; subst this
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨m', hm', hl⟩ := knuth_lemma huw hμ hm₂ hw₂ h
    have := hμ.1 _ _ _ hm' hm₁; subst this
    exact absurd hlt (not_lt.2 hl.le)

/-- **Decomposition lemma** (Roth–Sotomayor), the two "onto" halves: every woman preferring `ν`
is the `μ`-partner of a man preferring `μ`, and `ν` maps every man preferring `μ` into the women
preferring `ν`. With `prefSetM_maps` (`μ` maps these men into these women), `prefSetW_back`
(every such woman is a `ν`-partner of such a man) and `IsMatching`, both `μ` and `ν` are
bijections from the men preferring `μ` to the women preferring `ν`. -/
theorem stable_decomposition :
    (∀ w ∈ prefSetW uw μ ν, ∃ m ∈ prefSetM um μ ν, μ m = some w) ∧
      ∀ m ∈ prefSetM um μ ν, ∃ w ∈ prefSetW uw μ ν, ν m = some w := by
  set A := prefSetM um μ ν
  set B := prefSetW uw μ ν
  rcases A.eq_empty_or_nonempty with hA | ⟨m₀, hm₀⟩
  · refine ⟨fun w hw => ?_, fun m hm => by simp [hA] at hm⟩
    obtain ⟨m, hm, -⟩ := prefSetW_back hum huw hμ hν w hw
    simp [A, hA] at hm
  have : Nonempty M := ⟨m₀⟩
  have : Nonempty W := ⟨(prefSetM_maps huw hν m₀ hm₀).choose⟩
  choose! f hf using fun m hm => prefSetM_maps huw hν m hm
  choose! g hg using fun w hw => prefSetW_back hum huw hμ hν w hw
  have hfinj : Set.InjOn f A := fun m₁ h₁ m₂ h₂ h =>
    hμ.1 _ _ _ (hf m₁ h₁).1 (h ▸ (hf m₂ h₂).1)
  have hginj : Set.InjOn g B := fun w₁ h₁ w₂ h₂ h => by
    have e1 := (hg w₁ h₁).2; have e2 := (hg w₂ h₂).2
    rw [h, e2] at e1; exact (Option.some_injective _ e1).symm
  have hAB : A.card ≤ B.card := card_le_card_of_injOn f (fun m hm => (hf m hm).2) hfinj
  have hBA : B.card ≤ A.card := card_le_card_of_injOn g (fun w hw => (hg w hw).1) hginj
  constructor
  · intro w hw
    obtain ⟨m, hm, he⟩ := surj_on_of_inj_on_of_card_le (fun m (hm : m ∈ A) => f m)
      (fun m hm => (hf m hm).2) (fun m₁ m₂ h₁ h₂ h => hfinj h₁ h₂ h) hBA w hw
    exact ⟨m, hm, he ▸ (hf m hm).1⟩
  · intro m hm
    obtain ⟨w, hw, he⟩ := surj_on_of_inj_on_of_card_le (fun w (hw : w ∈ B) => g w)
      (fun w hw => (hg w hw).1) (fun w₁ w₂ h₁ h₂ h => hginj h₁ h₂ h) hAB m hm
    exact ⟨w, hw, he ▸ (hg w hw).2⟩

end Stable

/-! ### Join and meet -/

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem menJoin_spec {μ ν : M → Option W} {m : M} {w : W} (h : menJoin um μ ν m = some w) :
    (μ m = some w ∧ ∀ b, ν m = some b → um m b ≤ um m w) ∨
      (ν m = some w ∧ ∀ a, μ m = some a → um m a < um m w) := by
  unfold menJoin at h
  rcases hμm : μ m with _ | a <;> rcases hνm : ν m with _ | b <;> rw [hμm, hνm] at h
  · cases h
  · cases h; exact Or.inr ⟨rfl, fun a ha => by cases ha⟩
  · cases h; exact Or.inl ⟨rfl, fun b hb => by cases hb⟩
  · dsimp only at h
    split_ifs at h with hle
    · cases h; exact Or.inl ⟨rfl, fun b' hb' => by cases hb'; exact hle⟩
    · cases h; exact Or.inr ⟨rfl, fun a' ha' => by cases ha'; exact lt_of_not_ge hle⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem menMeet_spec {μ ν : M → Option W} {m : M} {w : W} (h : menMeet um μ ν m = some w) :
    (μ m = some w ∧ ∃ b, ν m = some b ∧ um m w ≤ um m b) ∨
      (ν m = some w ∧ ∃ a, μ m = some a ∧ um m w < um m a) := by
  unfold menMeet at h
  rcases hμm : μ m with _ | a <;> rcases hνm : ν m with _ | b <;> rw [hμm, hνm] at h
  · cases h
  · cases h
  · cases h
  · dsimp only at h
    split_ifs at h with hle
    · cases h; exact Or.inl ⟨rfl, b, rfl, hle⟩
    · cases h; exact Or.inr ⟨rfl, a, rfl, lt_of_not_ge hle⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The join gives each man at least his `μ`-partner. -/
theorem menJoin_ge_left {μ ν : M → Option W} : MenPrefers um (menJoin um μ ν) μ := by
  intro m a ha
  unfold menJoin
  rcases hνm : ν m with _ | b <;> simp only [ha]
  · exact ⟨a, rfl, le_rfl⟩
  · split_ifs with hle
    · exact ⟨a, rfl, le_rfl⟩
    · exact ⟨b, rfl, (lt_of_not_ge hle).le⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The join gives each man at least his `ν`-partner. -/
theorem menJoin_ge_right {μ ν : M → Option W} : MenPrefers um (menJoin um μ ν) ν := by
  intro m b hb
  unfold menJoin
  rcases hμm : μ m with _ | a <;> simp only [hb]
  · exact ⟨b, rfl, le_rfl⟩
  · split_ifs with hle
    · exact ⟨a, rfl, hle⟩
    · exact ⟨b, rfl, le_rfl⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The join is **below every upper bound** of `μ` and `ν` in the men's order. -/
theorem menJoin_le {μ ν ρ : M → Option W} (h₁ : MenPrefers um ρ μ)
    (h₂ : MenPrefers um ρ ν) : MenPrefers um ρ (menJoin um μ ν) := by
  intro m w hw
  rcases menJoin_spec hw with ⟨hμm, -⟩ | ⟨hνm, -⟩
  · exact h₁ m w hμm
  · exact h₂ m w hνm

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- Under strict preferences `MenPrefers` is antisymmetric, hence a partial order. -/
theorem MenPrefers_antisymm (hum : ∀ m, Function.Injective (um m)) {μ ν : M → Option W}
    (h₁ : MenPrefers um μ ν) (h₂ : MenPrefers um ν μ) : μ = ν := by
  funext m
  rcases hμm : μ m with _ | a
  · rcases hνm : ν m with _ | b
    · rfl
    · obtain ⟨_, h, -⟩ := h₁ m b hνm; rw [hμm] at h; cases h
  · obtain ⟨b, hb, hab⟩ := h₂ m a hμm
    obtain ⟨a', ha', hba⟩ := h₁ m b hb
    rw [hμm] at ha'; cases ha'
    rw [hb, hum m (le_antisymm hba hab)]

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The meet gives each man at most his `μ`-partner. -/
theorem menMeet_le_left {μ ν : M → Option W} : MenPrefers um μ (menMeet um μ ν) := by
  intro m w hw
  rcases menMeet_spec hw with ⟨hμm, -⟩ | ⟨-, a, ha, hlt⟩
  · exact ⟨w, hμm, le_rfl⟩
  · exact ⟨a, ha, hlt.le⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The meet gives each man at most his `ν`-partner. -/
theorem menMeet_le_right {μ ν : M → Option W} : MenPrefers um ν (menMeet um μ ν) := by
  intro m w hw
  rcases menMeet_spec hw with ⟨-, b, hb, hle⟩ | ⟨hνm, -⟩
  · exact ⟨b, hb, hle⟩
  · exact ⟨w, hνm, le_rfl⟩

omit [Fintype M] [Fintype W] [DecidableEq W] in
/-- The meet is **above every lower bound** of `μ` and `ν` in the men's order. -/
theorem le_menMeet {μ ν ρ : M → Option W} (h₁ : MenPrefers um μ ρ)
    (h₂ : MenPrefers um ν ρ) : MenPrefers um (menMeet um μ ν) ρ := by
  intro m w hw
  obtain ⟨a, ha, hla⟩ := h₁ m w hw
  obtain ⟨b, hb, hlb⟩ := h₂ m w hw
  unfold menMeet
  simp only [ha, hb]
  split_ifs
  · exact ⟨a, rfl, hla⟩
  · exact ⟨b, rfl, hlb⟩

section Stable

variable (hum : ∀ m, Function.Injective (um m)) (huw : ∀ w, Function.Injective (uw w))
  {μ ν : M → Option W} (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν)
include hum huw hμ hν

/-- `μ` and `ν` match the same men. -/
theorem exists_partner_of_stable (m : M) (w : W) (h : μ m = some w) : ∃ b, ν m = some b := by
  have hs : (ν m).isSome := ((rural_hospitals hum huw hμ hν).1 m).1 (by simp [h])
  exact Option.isSome_iff_exists.1 hs

/-- **The men's join of two stable matchings is a matching.** -/
theorem menJoin_isMatching : IsMatching (menJoin um μ ν) := by
  -- a woman taken from `μ` by one man and from `ν` by another leads to a contradiction
  have key : ∀ m₁ m₂ w, μ m₁ = some w → (∀ b, ν m₁ = some b → um m₁ b ≤ um m₁ w) →
      ν m₂ = some w → (∀ a, μ m₂ = some a → um m₂ a < um m₂ w) → m₁ = m₂ := by
    intro m₁ m₂ w h₁ h₁' h₂ h₂'
    by_contra hne
    obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m₁ w h₁
    obtain ⟨a, ha⟩ := exists_partner_of_stable hum huw hν hμ m₂ w h₂
    have hbw : b ≠ w := fun e => hne (hν.1 _ _ _ (e ▸ hb) h₂)
    have hb' : um m₁ b < um m₁ w := lt_of_le_of_ne (h₁' b hb) (fun e => hbw (hum m₁ e))
    obtain ⟨m', hm', hl⟩ := knuth_lemma huw hν h₁ hb hb'
    have := hν.1 _ _ _ hm' h₂; subst this
    obtain ⟨m'', hm'', hl'⟩ := knuth_lemma huw hμ h₂ ha (h₂' a ha)
    have := hμ.1 _ _ _ hm'' h₁; subst this
    exact absurd hl (not_lt.2 hl'.le)
  intro m₁ m₂ w h₁ h₂
  rcases menJoin_spec h₁ with ⟨a₁, a₁'⟩ | ⟨b₁, b₁'⟩ <;>
    rcases menJoin_spec h₂ with ⟨a₂, a₂'⟩ | ⟨b₂, b₂'⟩
  · exact hμ.1 _ _ _ a₁ a₂
  · exact key m₁ m₂ w a₁ a₁' b₂ b₂'
  · exact (key m₂ m₁ w a₂ a₂' b₁ b₁').symm
  · exact hν.1 _ _ _ b₁ b₂

/-- **Conway: the men's join of two stable matchings is stable.** -/
theorem menJoin_isStable : IsStableMatching um uw (menJoin um μ ν) := by
  refine ⟨menJoin_isMatching hum huw hμ hν, fun m w ⟨hm, hw⟩ => ?_⟩
  -- `m` prefers `w` to both of his partners
  have hmμ : ∀ a, μ m = some a → um m a < um m w := fun a ha => by
    obtain ⟨j, hj, hle⟩ := menJoin_ge_left (ν := ν) m a ha
    exact hle.trans_lt (hm j hj)
  have hmν : ∀ b, ν m = some b → um m b < um m w := fun b hb => by
    obtain ⟨j, hj, hle⟩ := menJoin_ge_right (μ := μ) m b hb
    exact hle.trans_lt (hm j hj)
  -- so `w` is matched in `μ` and in `ν` to men she prefers to `m`
  have hstμ : ∃ m₁, μ m₁ = some w ∧ uw w m ≤ uw w m₁ := by
    by_contra h; push Not at h
    exact hμ.2 m w ⟨hmμ, fun m' hm' => h m' hm'⟩
  have hstν : ∃ m₂, ν m₂ = some w ∧ uw w m ≤ uw w m₂ := by
    by_contra h; push Not at h
    exact hν.2 m w ⟨hmν, fun m' hm' => h m' hm'⟩
  obtain ⟨m₁, hm₁, hle₁⟩ := hstμ
  obtain ⟨m₂, hm₂, hle₂⟩ := hstν
  obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m₁ w hm₁
  by_cases hcase : um m₁ b ≤ um m₁ w
  · -- `m₁` keeps `w` in the join
    have hj : menJoin um μ ν m₁ = some w := by
      simp only [menJoin, hm₁, hb, ite_eq_left hcase]
    exact absurd (hw m₁ hj) (not_lt.2 hle₁)
  · -- `m₁` prefers `ν`; by the decomposition lemma `w` is taken in the join via `ν`
    push Not at hcase
    have hA : m₁ ∈ prefSetM um ν μ := mem_filter.2 ⟨mem_univ _, b, w, hb, hm₁, hcase⟩
    obtain ⟨w', hw', he⟩ := (stable_decomposition hum huw hν hμ).2 m₁ hA
    rw [hm₁] at he; cases he
    obtain ⟨m₃, hm₃, he₃⟩ := (stable_decomposition hum huw hν hμ).1 w hw'
    obtain ⟨b₃, a₃, hb₃, ha₃, hlt₃⟩ := (mem_filter.1 hm₃).2
    rw [he₃] at hb₃; cases hb₃
    have hj : menJoin um μ ν m₃ = some w := by
      simp only [menJoin, ha₃, he₃, ite_eq_right (not_le.2 hlt₃)]
    have := hν.1 _ _ _ he₃ hm₂; subst this
    exact absurd (hw m₃ hj) (not_lt.2 hle₂)

omit [Fintype M] [Fintype W] huw hμ hν in
/-- The men's meet does not depend on the order of `μ` and `ν`. -/
theorem menMeet_comm : menMeet um μ ν = menMeet um ν μ := by
  funext m
  unfold menMeet
  rcases hμm : μ m with _ | a <;> rcases hνm : ν m with _ | b
  · rfl
  · rfl
  · rfl
  · dsimp only
    by_cases hab : a = b
    · subst hab; simp
    · have hne : um m a ≠ um m b := fun e => hab (hum m e)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]
      · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]

/-- **The men's meet of two stable matchings is a matching.** -/
theorem menMeet_isMatching : IsMatching (menMeet um μ ν) := by
  have key : ∀ m₁ m₂ w, μ m₁ = some w → (∃ b, ν m₁ = some b ∧ um m₁ w ≤ um m₁ b) →
      ν m₂ = some w → (∃ a, μ m₂ = some a ∧ um m₂ w < um m₂ a) → m₁ = m₂ := by
    intro m₁ m₂ w h₁ ⟨b, hb, hle⟩ h₂ ⟨a, ha, hlt⟩
    have hA : m₂ ∈ prefSetM um μ ν := mem_filter.2 ⟨mem_univ _, a, w, ha, h₂, hlt⟩
    obtain ⟨w', hw', he⟩ := (stable_decomposition hum huw hμ hν).2 m₂ hA
    rw [h₂] at he; cases he
    obtain ⟨m, hm, he⟩ := (stable_decomposition hum huw hμ hν).1 w hw'
    have := hμ.1 _ _ _ he h₁; subst this
    obtain ⟨w₁, w₁', h₁', h₁'', hlt₁⟩ := (mem_filter.1 hm).2
    rw [h₁] at h₁'; cases h₁'
    rw [hb] at h₁''; cases h₁''
    exact absurd hle (not_le.2 hlt₁)
  intro m₁ m₂ w h₁ h₂
  rcases menMeet_spec h₁ with ⟨a₁, a₁'⟩ | ⟨b₁, b₁'⟩ <;>
    rcases menMeet_spec h₂ with ⟨a₂, a₂'⟩ | ⟨b₂, b₂'⟩
  · exact hμ.1 _ _ _ a₁ a₂
  · exact key m₁ m₂ w a₁ a₁' b₂ b₂'
  · exact (key m₂ m₁ w a₂ a₂' b₁ b₁').symm
  · exact hν.1 _ _ _ b₁ b₂

/-- Core of the stability of the meet: `m` prefers `w` to his `μ`-partner. -/
theorem menMeet_aux (m : M) (w : W) (hmμ : ∀ a, μ m = some a → um m a < um m w)
    (hw : ∀ m', menMeet um μ ν m' = some w → uw w m' < uw w m) : False := by
  obtain ⟨m₁, hm₁, hle₁⟩ : ∃ m₁, μ m₁ = some w ∧ uw w m ≤ uw w m₁ := by
    by_contra h; push Not at h
    exact hμ.2 m w ⟨hmμ, fun m' hm' => h m' hm'⟩
  obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m₁ w hm₁
  by_cases hc : um m₁ w ≤ um m₁ b
  · have hj : menMeet um μ ν m₁ = some w := by
      simp only [menMeet, hm₁, hb, ite_eq_left hc]
    exact absurd (hw m₁ hj) (not_lt.2 hle₁)
  push Not at hc
  obtain ⟨m₂, hm₂, hl₂⟩ := knuth_lemma huw hν hm₁ hb hc
  obtain ⟨a₂, ha₂⟩ := exists_partner_of_stable hum huw hν hμ m₂ w hm₂
  by_cases hc₂ : um m₂ w < um m₂ a₂
  · have hj : menMeet um μ ν m₂ = some w := by
      simp only [menMeet, ha₂, hm₂, ite_eq_right (not_le.2 hc₂)]
    exact absurd (hw m₂ hj) (not_lt.2 (hle₁.trans hl₂.le))
  push Not at hc₂
  rcases hc₂.lt_or_eq with hlt | heq
  · obtain ⟨m', hm', hl'⟩ := knuth_lemma huw hμ hm₂ ha₂ hlt
    have := hμ.1 _ _ _ hm' hm₁; subst this
    exact absurd hl₂ (not_lt.2 hl'.le)
  · have := hum m₂ heq; subst this
    have := hμ.1 _ _ _ ha₂ hm₁; subst this
    exact absurd hl₂ (lt_irrefl _)

/-- **Conway: the men's meet of two stable matchings is stable.** -/
theorem menMeet_isStable : IsStableMatching um uw (menMeet um μ ν) := by
  refine ⟨menMeet_isMatching hum huw hμ hν, fun m w ⟨hm, hw⟩ => ?_⟩
  rcases hμm : μ m with _ | a
  · exact menMeet_aux hum huw hμ hν m w (fun a ha => by rw [hμm] at ha; cases ha) hw
  obtain ⟨b, hb⟩ := exists_partner_of_stable hum huw hμ hν m a hμm
  by_cases hab : um m a ≤ um m b
  · have hj : menMeet um μ ν m = some a := by simp only [menMeet, hμm, hb, ite_eq_left hab]
    exact menMeet_aux hum huw hμ hν m w
      (fun a' ha' => by rw [hμm] at ha'; cases ha'; exact hm a hj) hw
  · have hj : menMeet um μ ν m = some b := by
      simp only [menMeet, hμm, hb, ite_eq_right hab]
    rw [menMeet_comm hum] at hw
    exact menMeet_aux hum huw hν hμ m w
      (fun b' hb' => by rw [hb] at hb'; cases hb'; exact hm b hj) hw

end Stable

/-! ### Example: the meet can be a new stable matching -/

/-- Men's rankings in `latEx` (higher is better): man `m` ranks `m ≻ m⊕1 ≻ m⊕2 ≻ m⊕3`. -/
def latMen : Fin 4 → Fin 4 → ℕ := ![![3, 2, 1, 0], ![2, 3, 0, 1], ![1, 0, 3, 2], ![0, 1, 2, 3]]

/-- Women's rankings in `latEx`: woman `w` ranks `w⊕1 ≻ w ≻ w⊕2 ≻ w⊕3`. -/
def latWomen : Fin 4 → Fin 4 → ℕ :=
  ![![2, 3, 1, 0], ![3, 2, 0, 1], ![1, 0, 2, 3], ![0, 1, 3, 2]]

instance (a b : Fin 4 → Fin 4 → ℕ) (μ : Fin 4 → Option (Fin 4)) :
    Decidable (StableNat a b μ) := by
  unfold StableNat; infer_instance

/-- Men-optimal in the first block, women-optimal in the second. -/
def latNu₁ : Fin 4 → Option (Fin 4) := ![some 0, some 1, some 3, some 2]

/-- Women-optimal in the first block, men-optimal in the second. -/
def latNu₂ : Fin 4 → Option (Fin 4) := ![some 1, some 0, some 2, some 3]

/-- Women-optimal in both blocks. -/
def latBot : Fin 4 → Option (Fin 4) := ![some 1, some 0, some 3, some 2]

theorem latMen_injective (m : Fin 4) :
    Function.Injective (fun w => (latMen m w : ℝ)) := by
  intro a b h
  have h' : latMen m a = latMen m b := by simp only at h; exact_mod_cast h
  clear h; revert h'; revert a b; revert m; decide

theorem latWomen_injective (w : Fin 4) :
    Function.Injective (fun m => (latWomen w m : ℝ)) := by
  intro a b h
  have h' : latWomen w a = latWomen w b := by simp only at h; exact_mod_cast h
  clear h; revert h'; revert a b; revert w; decide

theorem latEx_stable_iff (μ : Fin 4 → Option (Fin 4)) :
    IsStableMatching (fun m w => (latMen m w : ℝ)) (fun w m => (latWomen w m : ℝ)) μ ↔
      StableNat latMen latWomen μ :=
  isStableMatching_natCast_iff _ _ _

theorem latNu₁_stable :
    IsStableMatching (fun m w => (latMen m w : ℝ)) (fun w m => (latWomen w m : ℝ)) latNu₁ :=
  (latEx_stable_iff _).2 (by decide)

theorem latNu₂_stable :
    IsStableMatching (fun m w => (latMen m w : ℝ)) (fun w m => (latWomen w m : ℝ)) latNu₂ :=
  (latEx_stable_iff _).2 (by decide)

/-- The meet of `latNu₁` and `latNu₂` is `latBot`, which is neither of them. -/
theorem latEx_menMeet :
    menMeet (fun m w => (latMen m w : ℝ)) latNu₁ latNu₂ = latBot ∧ latBot ≠ latNu₁ ∧
      latBot ≠ latNu₂ := by
  refine ⟨?_, fun h => by simpa [latBot, latNu₁] using congrFun h 0,
    fun h => by simpa [latBot, latNu₂] using congrFun h 2⟩
  funext m
  fin_cases m <;> norm_num [menMeet, latNu₁, latNu₂, latBot, latMen]

/-- The meet `latBot` is stable, by `menMeet_isStable`. -/
theorem latBot_stable :
    IsStableMatching (fun m w => (latMen m w : ℝ)) (fun w m => (latWomen w m : ℝ)) latBot :=
  latEx_menMeet.1 ▸ menMeet_isStable latMen_injective latWomen_injective latNu₁_stable
    latNu₂_stable

/-- The identity matching (men-optimal in both blocks). -/
def latTop : Fin 4 → Option (Fin 4) := ![some 0, some 1, some 2, some 3]

/-- `latEx` has **exactly four** stable matchings. -/
theorem latEx_stable_iff_four (μ : Fin 4 → Option (Fin 4)) :
    StableNat latMen latWomen μ ↔ μ = latTop ∨ μ = latNu₁ ∨ μ = latNu₂ ∨ μ = latBot := by
  have h : ∀ a b c d : Option (Fin 4), StableNat latMen latWomen ![a, b, c, d] ↔
      ![a, b, c, d] = latTop ∨ ![a, b, c, d] = latNu₁ ∨ ![a, b, c, d] = latNu₂ ∨
        ![a, b, c, d] = latBot := by
    decide +kernel
  have hμ : μ = ![μ 0, μ 1, μ 2, μ 3] := by funext i; fin_cases i <;> rfl
  rw [hμ]; exact h _ _ _ _

/-- The join of `latNu₁` and `latNu₂` is `latTop`, again a third stable matching. -/
theorem latEx_menJoin : menJoin (fun m w => (latMen m w : ℝ)) latNu₁ latNu₂ = latTop := by
  funext m
  fin_cases m <;> norm_num [menJoin, latNu₁, latNu₂, latTop, latMen]

end Econ
