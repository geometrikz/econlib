/-
# Bala–Goyal one-way flow: strict Nash networks are wheels or empty

Reference. V. Bala and S. Goyal (2000), "A Noncooperative Model of Network
Formation", *Econometrica* 68(5), §3 (one-way flow, no decay); M. O. Jackson
(2008), *Social and Economic Networks*, §11.2 (cited descriptively; result
numbers not checked against the text).

Same model as `BalaGoyalOneWay.lean`: `n = m + 2` agents, `i` observes `j` if
there is a chain of links from `i` to `j` each sponsored by its tail, and
`payoffᵢ = (agents observed) − c · (links sponsored)`.

A **wheel** (`IsWheel`) is a network in which every agent sponsors exactly one
link, to `σ i` say, where the permutation `σ` has a single orbit: the agents
form one directed cycle. The labelled wheel `k ↦ k + 1` is one
(`wheel_isWheel`).

**Results.**
* `strict_wheel_or_empty`: for `c ≥ 0` every strict Nash network is the empty
  network or a wheel (BG's characterization, one-way flow).
* `isWheel_strict`: every wheel is strict Nash for `0 < c < n − 1`;
  `isWheel_not_strict`: no wheel is strict Nash for `c ≥ n − 1`.
* `strict_iff`: for `0 < c < n − 1`, a network is strict Nash iff it is a
  wheel, or it is empty and `c > 1`. So for `0 < c ≤ 1` the wheels are the
  only strict Nash networks.
* `strict_iff_empty`: for `c > 1` and `c ≥ n − 1`, only the empty network is
  strict Nash.
* `strict_iff_pos`: the two combined, for every `c > 0`: strict Nash iff
  (empty and `c > 1`) or (a wheel and `c < n − 1`). In particular for `n = 2`,
  `c = 1` no network is strict Nash.

As in `BalaGoyalOneWay.lean`, an agent may list itself, unlike in BG; a
self-link never occurs in a strict Nash network (`strict_no_self`), so the
characterization is the same.

Proof outline. In a strict Nash network nobody links to itself, and nobody is
the target of two links (the second sponsor `i` of a link to `j`, sharing `j`
with `k`, could link to `k` instead). If someone sponsors a link, everyone
does (an agent without links could link to the sponsor). Counting links, each
agent then sponsors exactly one, along a permutation; and if `i` and `j` did
not observe each other, each would gain by relinking to the other, which is
impossible for both.
-/
module

public import EconLean.Networks.BalaGoyalOneWayNash
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Perm

@[expose] public section

noncomputable section

namespace Econ

namespace BalaGoyalOneWay

open Finset
open scoped Classical

variable {m : ℕ}

/-- A wheel: every agent links to exactly one agent, `σ i`, along a
permutation `σ` with a single orbit. -/
def IsWheel (g : Profile m) : Prop :=
  ∃ σ : Equiv.Perm (Fin (m + 2)), (∀ i, g i = {σ i}) ∧ ∀ i j, ∃ k : ℕ, (σ ^ k) i = j

theorem one_le_reach (g : Profile m) (i : Fin (m + 2)) : 1 ≤ reach g i :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩

theorem reach_le_of_imp {g g' : Profile m} {i i' : Fin (m + 2)}
    (H : ∀ b, Observes g i b → Observes g' i' b) : reach g i ≤ reach g' i' := by
  unfold reach
  exact card_le_card fun b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact H b hb

/-- A different link set that weakly raises reach and adds no links
contradicts strict Nash. -/
theorem not_strict_of_le {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    {i : Fin (m + 2)} {s : Finset (Fin (m + 2))} (hs : s ≠ g i)
    (hr : reach g i ≤ reach (Function.update g i s) i) (hcard : s.card ≤ (g i).card) :
    False := by
  have h1 := h i s hs
  unfold payoff at h1
  simp only [Function.update_self] at h1
  have hr' : (reach g i : ℝ) ≤ reach (Function.update g i s) i := by exact_mod_cast hr
  have hc' : (s.card : ℝ) ≤ (g i).card := by exact_mod_cast hcard
  have := mul_le_mul_of_nonneg_left hc' hc
  linarith

/-- No self-links in a strict Nash network. -/
theorem strict_no_self {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    (i : Fin (m + 2)) : i ∉ g i := by
  intro hi
  refine not_strict_of_le hc h (s := (g i).erase i) (fun he => ?_)
    (reach_le_of_imp fun b hb => ?_) (card_erase_le)
  · have := congrArg (i ∈ ·) he; simp [hi] at this
  · induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      by_cases ha : a = i
      · by_cases hbi : b = i
        · rw [hbi]; exact Relation.ReflTransGen.refl
        · refine ih.tail ?_
          rw [ha] at hab ⊢
          rw [Function.update_self]
          exact mem_erase.2 ⟨hbi, hab⟩
      · exact ih.tail (by rw [Function.update_of_ne ha]; exact hab)

/-- In a strict Nash network nobody is the target of two links. -/
theorem strict_in_unique {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    {i k j : Fin (m + 2)} (hik : i ≠ k) (hi : j ∈ g i) (hk : j ∈ g k) : False := by
  have hjk : j ≠ k := fun e => strict_no_self hc h k (by subst e; exact hk)
  have hjs : j ∉ insert k ((g i).erase j) := by simp [hjk]
  refine not_strict_of_le hc h (s := insert k ((g i).erase j))
    (fun he => hjs (by rw [he]; exact hi))
    (reach_le_of_imp fun b hb => ?_) ?_
  · induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      by_cases ha : a = i
      · by_cases hbj : b = j
        · rw [hbj]
          refine Relation.ReflTransGen.head (b := k) ?_ (Relation.ReflTransGen.single ?_)
          · show k ∈ Function.update g i _ i
            rw [Function.update_self]; exact mem_insert_self _ _
          · show j ∈ Function.update g i _ k
            rw [Function.update_of_ne (Ne.symm hik)]; exact hk
        · refine ih.tail ?_
          rw [ha] at hab ⊢
          rw [Function.update_self]
          exact mem_insert_of_mem (mem_erase.2 ⟨hbj, hab⟩)
      · exact ih.tail (by rw [Function.update_of_ne ha]; exact hab)
  · calc (insert k ((g i).erase j)).card ≤ ((g i).erase j).card + 1 := card_insert_le _ _
      _ = (g i).card := card_erase_add_one hi

/-- If someone sponsors a link in a strict Nash network, everyone does. -/
theorem strict_all_link {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    {l : Fin (m + 2)} (hl : (g l).Nonempty) (k : Fin (m + 2)) : (g k).Nonempty := by
  by_contra hk
  rw [not_nonempty_iff_eq_empty] at hk
  have h1 := h l ∅ (fun he => by rw [← he] at hl; simp at hl)
  have h2 := h k {l} (by rw [hk]; simp)
  unfold payoff at h1 h2
  simp only [Function.update_self, card_empty, Nat.cast_zero, mul_zero, sub_zero,
    card_singleton, Nat.cast_one, mul_one, hk] at h1 h2
  have hr0 : (1 : ℝ) ≤ reach (Function.update g l ∅) l := by exact_mod_cast one_le_reach _ l
  have hr2 : (reach g l : ℝ) ≤ reach (Function.update g k {l}) k := by
    exact_mod_cast reach_le_of_imp fun b hb => by
      induction hb with
      | refl => exact Relation.ReflTransGen.single (by simp)
      | @tail a b _ hab ih =>
        have hak : a ≠ k := by rintro rfl; rw [hk] at hab; simp at hab
        exact ih.tail (by rw [Function.update_of_ne hak]; exact hab)
  have hgk : Function.update g k ∅ = g := by rw [← hk]; exact Function.update_eq_self k g
  have hrk : (reach g k : ℝ) ≤ 1 := by
    have := reach_update_empty g k
    rw [hgk] at this
    exact_mod_cast this
  have hl1 : (1 : ℝ) ≤ (g l).card := by exact_mod_cast card_pos.2 hl
  have := mul_le_mul_of_nonneg_left hl1 hc
  linarith

/-- Counting: if everyone sponsors a link in a strict Nash network, everyone
sponsors exactly one. -/
theorem strict_card_one {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    (hall : ∀ k, (g k).Nonempty) (i : Fin (m + 2)) : (g i).card = 1 := by
  have hinj : Set.InjOn (fun p : (_ : Fin (m + 2)) × Fin (m + 2) => p.2)
      (univ.sigma g : Set ((_ : Fin (m + 2)) × Fin (m + 2))) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ he
    simp only [mem_coe, mem_sigma, mem_univ, true_and] at h₁ h₂ he
    subst he
    by_cases hi : i₁ = i₂
    · subst hi; rfl
    · exact (strict_in_unique hc h hi h₁ h₂).elim
  have hsum : ∑ k, (g k).card ≤ m + 2 := by
    rw [← card_sigma]
    exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj).trans (by simp)
  have h2 : ∑ k ∈ univ.erase i, 1 ≤ ∑ k ∈ univ.erase i, (g k).card :=
    sum_le_sum fun k _ => card_pos.2 (hall k)
  rw [← add_sum_erase _ _ (mem_univ i)] at hsum
  simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin] at h2
  have := card_pos.2 (hall i)
  omega

/-- If everyone sponsors a link in a strict Nash network, the links follow a
permutation. -/
theorem strict_perm {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g)
    (hall : ∀ k, (g k).Nonempty) : ∃ σ : Equiv.Perm (Fin (m + 2)), ∀ i, g i = {σ i} := by
  have hone := fun i => card_eq_one.1 (strict_card_one hc h hall i)
  choose f hf using hone
  have hinj : Function.Injective f := by
    intro i₁ i₂ he
    by_contra hi
    have h₁ : f i₁ ∈ g i₁ := by rw [hf]; simp
    have h₂ : f i₁ ∈ g i₂ := by rw [he, hf]; simp
    exact strict_in_unique hc h hi h₁ h₂
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem observes_perm_iff {g : Profile m} {σ : Equiv.Perm (Fin (m + 2))}
    (hg : ∀ i, g i = {σ i}) (i j : Fin (m + 2)) :
    Observes g i j ↔ ∃ k : ℕ, (σ ^ k) i = j := by
  constructor
  · intro hij
    induction hij with
    | refl => exact ⟨0, by simp⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, hk⟩ := ih
      have hab' : b = σ a := by simpa [hg] using hab
      exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hk, hab']⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ?_
      show (σ ^ (k + 1)) i ∈ g ((σ ^ k) i)
      rw [hg, pow_succ', Equiv.Perm.mul_apply]
      exact mem_singleton_self _

theorem observes_symm_of_perm {g : Profile m} {σ : Equiv.Perm (Fin (m + 2))}
    (hg : ∀ i, g i = {σ i}) {i j : Fin (m + 2)} (hij : Observes g i j) : Observes g j i := by
  obtain ⟨k, rfl⟩ := (observes_perm_iff hg i j).1 hij
  refine (observes_perm_iff hg _ _).2 ⟨orderOf σ * k - k, ?_⟩
  have hle : k ≤ orderOf σ * k := by have := orderOf_pos σ; nlinarith
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, pow_mul,
    pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

/-- Relinking to `j`: if `j` does not observe `i`, then `i`, linking only to
`j`, observes itself and everyone `j` observes. -/
theorem reach_link_to (g : Profile m) {i j : Fin (m + 2)} (hji : ¬ Observes g j i) :
    reach g j + 1 ≤ reach (Function.update g i {j}) i := by
  have hlift : ∀ b, Observes g j b → Observes (Function.update g i {j}) j b := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hja hab ih =>
      have hai : a ≠ i := by rintro rfl; exact hji hja
      exact ih.tail (by rw [Function.update_of_ne hai]; exact hab)
  unfold reach
  rw [← card_insert_of_notMem (s := univ.filter (Observes g j)) (a := i) (by simp [hji])]
  refine card_le_card fun b hb => ?_
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
  rcases hb with rfl | hb
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head (by simp) (hlift b hb)

/-- In a strict Nash network whose links follow a permutation, everyone
observes everyone. -/
theorem strict_observes_all {c : ℝ} {g : Profile m} (h : IsStrictNash c g)
    {σ : Equiv.Perm (Fin (m + 2))} (hg : ∀ i, g i = {σ i}) (i j : Fin (m + 2)) :
    Observes g i j := by
  by_contra hij
  have hji : ¬ Observes g j i := fun e => hij (observes_symm_of_perm hg e)
  have key : ∀ a b, ¬ Observes g a b → ¬ Observes g b a → reach g b + 1 < reach g a := by
    intro a b hab hba
    have hne : ({b} : Finset _) ≠ g a := by
      rw [hg]; intro he
      apply hab; rw [singleton_inj] at he; rw [he]
      exact Relation.ReflTransGen.single (by show σ a ∈ g a; rw [hg]; simp)
    have h1 := h a {b} hne
    unfold payoff at h1
    simp only [Function.update_self, hg a, card_singleton] at h1
    have h2 := reach_link_to g hba
    have h3 : (reach (Function.update g a {b}) a : ℝ) < reach g a := by linarith
    have h4 : reach (Function.update g a {b}) a < reach g a := by exact_mod_cast h3
    omega
  have := key i j hij hji
  have := key j i hji hij
  omega

/-- **Bala–Goyal (one-way flow): every strict Nash network is empty or a
wheel** (for `c ≥ 0`). -/
theorem strict_wheel_or_empty {c : ℝ} (hc : 0 ≤ c) {g : Profile m} (h : IsStrictNash c g) :
    g = (fun _ => ∅) ∨ IsWheel g := by
  by_cases hne : ∃ l, (g l).Nonempty
  · right
    obtain ⟨l, hl⟩ := hne
    obtain ⟨σ, hσ⟩ := strict_perm hc h (strict_all_link hc h hl)
    exact ⟨σ, hσ, fun i j => (observes_perm_iff hσ i j).1 (strict_observes_all h hσ i j)⟩
  · left
    funext i
    exact not_nonempty_iff_eq_empty.1 fun hi => hne ⟨i, hi⟩

theorem IsWheel.observes {g : Profile m} (hw : IsWheel g) (i j : Fin (m + 2)) :
    Observes g i j := by
  obtain ⟨σ, hσ, hcyc⟩ := hw
  exact (observes_perm_iff hσ i j).2 (hcyc i j)

theorem IsWheel.reach_eq {g : Profile m} (hw : IsWheel g) (i : Fin (m + 2)) :
    reach g i = m + 2 := by
  unfold reach
  rw [filter_true_of_mem fun b _ => hw.observes i b, card_univ, Fintype.card_fin]

/-- The labelled wheel `k ↦ k + 1` is a wheel. -/
theorem wheel_isWheel : IsWheel (wheel (m := m)) :=
  ⟨Equiv.addRight 1, fun _ => rfl,
    fun i j => (observes_perm_iff (fun _ => rfl) i j).1 (observes_wheel i j)⟩

/-- **Every wheel is a strict Nash network** for `0 < c < n − 1`. -/
theorem isWheel_strict {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) {g : Profile m}
    (hw : IsWheel g) : IsStrictNash c g := by
  have hreach := hw.reach_eq
  obtain ⟨σ, hσ, hcyc⟩ := hw
  have hfix : ∀ i, σ i ≠ i := by
    intro i hi
    have hpow : ∀ k : ℕ, (σ ^ k) i = i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi]
    obtain ⟨k, hk⟩ := hcyc i (i + 1)
    rw [hpow] at hk
    have := congrArg (· - i) hk
    simp at this
  intro i s hs
  unfold payoff
  rw [hreach i, hσ i, card_singleton]
  simp only [Function.update_self]
  have hR : ((reach (Function.update g i s) i : ℕ) : ℝ) ≤ m + 2 := by
    exact_mod_cast reach_le _ i
  by_cases he : s = ∅
  · subst he
    have h1 : ((reach (Function.update g i ∅) i : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast reach_update_empty _ i
    simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero]
    push_cast
    linarith
  · have hne : s.Nonempty := nonempty_iff_ne_empty.2 he
    by_cases hn : σ i ∈ s
    · have hsub : ({σ i} : Finset (Fin (m + 2))) ⊂ s :=
        ssubset_of_subset_of_ne (singleton_subset_iff.2 hn) (fun e => hs (by rw [hσ, e]))
      have h2 : (2 : ℝ) ≤ s.card := by
        have := card_lt_card hsub
        rw [card_singleton] at this
        exact_mod_cast this
      push_cast
      nlinarith
    · have hno : ∀ b, Observes (Function.update g i s) i b → b ≠ σ i := by
        intro b hb
        induction hb with
        | refl => exact (hfix i).symm
        | @tail a b _ hab _ =>
          by_cases hai : a = i
          · rw [hai, Function.update_self] at hab
            exact fun e => hn (e ▸ hab)
          · rw [Function.update_of_ne hai, hσ, mem_singleton] at hab
            rw [hab]
            exact fun e => hai (σ.injective e)
      have h1 : ((reach (Function.update g i s) i : ℕ) : ℝ) ≤ m + 1 := by
        have : reach (Function.update g i s) i ≤ m + 1 := by
          unfold reach
          refine (card_le_card (t := univ.erase (σ i)) fun b hb => ?_).trans (by simp)
          simp only [mem_filter, mem_univ, true_and] at hb
          exact mem_erase.2 ⟨hno b hb, mem_univ _⟩
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.2 hne
      push_cast
      nlinarith

/-- **No wheel is strict Nash for `c ≥ n − 1`**: dropping one's link is then
weakly profitable. -/
theorem isWheel_not_strict {c : ℝ} (hc : m + 1 ≤ c) {g : Profile m} (hw : IsWheel g) :
    ¬ IsStrictNash c g := by
  intro h
  have hr := hw.reach_eq 0
  obtain ⟨σ, hσ, -⟩ := hw
  have h1 := h 0 ∅ (by rw [hσ]; exact (singleton_ne_empty _).symm)
  unfold payoff at h1
  simp only [Function.update_self, hσ 0, hr, card_empty, card_singleton] at h1
  have h0 : (1 : ℝ) ≤ reach (Function.update g 0 ∅) 0 := by exact_mod_cast one_le_reach _ _
  push_cast at h1
  linarith

/-- **Characterization for `0 < c < n − 1`**: strict Nash iff a wheel, or
empty with `c > 1`. -/
theorem strict_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < m + 1) (g : Profile m) :
    IsStrictNash c g ↔ (1 < c ∧ g = fun _ => ∅) ∨ IsWheel g := by
  constructor
  · intro h
    rcases strict_wheel_or_empty hc0.le h with he | hw
    · subst he
      exact Or.inl ⟨empty_strict_iff.1 h, rfl⟩
    · exact Or.inr hw
  · rintro (⟨h1, rfl⟩ | hw)
    · exact empty_strict_iff.2 h1
    · exact isWheel_strict hc0 hc1 hw

/-- **Characterization for large costs**: if `c > 1` and `c ≥ n − 1`, only
the empty network is strict Nash. -/
theorem strict_iff_empty {c : ℝ} (hc1 : 1 < c) (hc : m + 1 ≤ c) (g : Profile m) :
    IsStrictNash c g ↔ g = fun _ => ∅ := by
  constructor
  · intro h
    rcases strict_wheel_or_empty (by linarith) h with he | hw
    · exact he
    · exact absurd h (isWheel_not_strict hc hw)
  · rintro rfl
    exact empty_strict_iff.2 hc1

/-- **Characterization for every `c > 0`**: strict Nash iff empty with
`c > 1`, or a wheel with `c < n − 1`. -/
theorem strict_iff_pos {c : ℝ} (hc0 : 0 < c) (g : Profile m) :
    IsStrictNash c g ↔ (1 < c ∧ g = fun _ => ∅) ∨ (c < m + 1 ∧ IsWheel g) := by
  constructor
  · intro h
    rcases strict_wheel_or_empty hc0.le h with he | hw
    · subst he
      exact Or.inl ⟨empty_strict_iff.1 h, rfl⟩
    · exact Or.inr ⟨lt_of_not_ge fun hc => isWheel_not_strict hc hw h, hw⟩
  · rintro (⟨h1, rfl⟩ | ⟨hc1, hw⟩)
    · exact empty_strict_iff.2 h1
    · exact isWheel_strict hc0 hc1 hw

end BalaGoyalOneWay

end Econ
