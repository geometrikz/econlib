/-
# Peleg (1970): order-preserving utilities for incomplete preferences

`GE.IncompletePreferences` proves Schmeidler-type existence of maximal-element
equilibria *assuming* a measurable family of continuous utilities that are
strictly order-preserving for each trader's strict preference. This file derives
such utilities under a Peleg-type spaciousness condition, so the existence
theorem no longer assumes a utility. It is a special case of Schmeidler (1969),
not his theorem: spaciousness and open lower contour sets are extra assumptions.

## Setting

Only the strict part `P R` of a relation `R` on the orthant is used. It need
not be negatively transitive (so `R` need not be complete), and nothing is
assumed about `R` beyond `P R`. `SpaciousPref R` asks, on the orthant,

* `P R` is transitive;
* strict upper and strict lower contour sets are relatively open;
* **spaciousness** (Peleg 1970): if `y ≻ x` then every point of the closure of
  the strict upper set of `y` is strictly preferred to `x`.

Together with monotonicity (`MonotonePref R`: `y ≫ x ⇒ y ≻ x`) this gives

* `continuous_pelegFun`, `pelegFun_lt`: a continuous `u` with `y ≻ x ⇒ u x < u y`
  on the orthant. This is an orthant variant in the spirit of Peleg (1970).
  Peleg assumes only open upper sections plus spaciousness and gets an
  order-preserving function. Here both contour sets are open and the preference
  is monotone, which yields continuity (closer to Sondermann 1980);
* `measurable_pelegUtil`: `a ↦ u_a` is measurable when `{a | x ≻ₐ y}` is;
* `pelegEconomy_exists_maxEquilibrium`: Schmeidler-type existence of an
  equilibrium in maximal elements, in the core, with no utility assumed.

Witness: Bewley's strict unanimity (`y ≻ x` iff every one of finitely many
utilities strictly increases) satisfies all hypotheses. On the orthant its
strict part is not that of any complete transitive relation
(`not_rational_strictUnanimity_bwV`). The weak relation `strictUnanimity v`
used to encode it ("not unanimously worse") is itself complete but
intransitive; the incompleteness is in the incomparability of the strict part.
For this witness the sum of the finitely many utilities is already a strictly
order-preserving utility, so the witness shows the hypotheses are satisfiable
by incomplete preferences; it does not need the Peleg construction.

## Construction

For a base point `b ≥ 0`, `rayU R b v = sup {t ∈ [0,1] | v ≻ b + t𝟙}`. It is
weakly order-preserving by transitivity, lower semicontinuous because strict
upper sets are open, and upper semicontinuous by spaciousness. If `y ≻ x`, some
base point `b ≫ x` with `y ≻ b` lies in a countable dense sequence, and then
`rayU R b x = 0 < rayU R b y`. The utility is `∑ₙ 2⁻ⁿ rayU R bₙ (x⁺)`.

## Scope

Spaciousness is an assumption, as in Peleg (1970); no proof that it follows
from the other conditions is known here, and the ray construction can fail
without it. Openness of both strict contour sets and spaciousness do not
force completeness (the witness). Schmeidler's (1971) theorem shows that a
closed preorder with open strict part on a connected space is complete, so the
weak relation is deliberately not assumed closed here.
-/
module

public import EconLean.GE.IncompletePreferences

@[expose] public section

noncomputable section

namespace Econ

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace Topology

section Peleg

variable {ι : Type*} [Fintype ι]

/-- **Spacious strict preference** (Peleg 1970), on the orthant: the strict part
of `R` is transitive, has relatively open upper and lower contour sets, and the
closure of the strict upper set of `y` lies in the strict upper set of any `x`
with `y ≻ x`. -/
structure SpaciousPref (R : (ι → ℝ) → (ι → ℝ) → Prop) : Prop where
  /-- The strict preference is transitive. -/
  trans : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → P R x y → P R y z → P R x z
  /-- Strict upper contour sets are relatively open. -/
  upper_open : ∀ c v, 0 ≤ c → 0 ≤ v → P R v c → ∀ᶠ w in 𝓝 v, 0 ≤ w → P R w c
  /-- Strict lower contour sets are relatively open. -/
  lower_open : ∀ c v, 0 ≤ c → 0 ≤ v → P R c v → ∀ᶠ w in 𝓝 v, 0 ≤ w → P R c w
  /-- Spaciousness: `y ≻ x` and `v ∈ cl {w ≻ y}` imply `v ≻ x`. -/
  spacious : ∀ x y v, 0 ≤ x → 0 ≤ y → 0 ≤ v → P R y x →
    v ∈ closure {w | 0 ≤ w ∧ P R w y} → P R v x

variable {R : (ι → ℝ) → (ι → ℝ) → Prop}

omit [Fintype ι] in
theorem add_diag_nonneg {b : ι → ℝ} (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ b + diag t :=
  fun i => by
    have h := hb i
    rw [Pi.zero_apply] at h
    show 0 ≤ b i + t; linarith

/-- The levels `t ∈ [0,1]` with `v ≻ b + t𝟙`. -/
def rayT (R : (ι → ℝ) → (ι → ℝ) → Prop) (b v : ι → ℝ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ P R v (b + diag t)}

/-- The ray utility `sup {t ∈ [0,1] | v ≻ b + t𝟙}` (`0` if there is none). -/
def rayU (R : (ι → ℝ) → (ι → ℝ) → Prop) (b v : ι → ℝ) : ℝ := sSup (rayT R b v)

omit [Fintype ι] in
theorem bddAbove_rayT {b v : ι → ℝ} : BddAbove (rayT R b v) := ⟨1, fun _ ht => ht.1.2⟩

omit [Fintype ι] in
theorem rayU_nonneg {b v : ι → ℝ} : 0 ≤ rayU R b v := by
  rcases (rayT R b v).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · simp [rayU, h]
  · exact ht.1.1.trans (le_csSup bddAbove_rayT ht)

omit [Fintype ι] in
theorem rayU_le_one {b v : ι → ℝ} : rayU R b v ≤ 1 := by
  rcases (rayT R b v).eq_empty_or_nonempty with h | h
  · simp [rayU, h]
  · exact csSup_le h fun _ ht => ht.1.2

omit [Fintype ι] in
theorem le_rayU {b v : ι → ℝ} {t : ℝ} (ht : t ∈ rayT R b v) : t ≤ rayU R b v :=
  le_csSup bddAbove_rayT ht

omit [Fintype ι] in
theorem rayT_nonempty {b v : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : s < rayU R b v) :
    (rayT R b v).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  rw [rayU, hne, Real.sSup_empty] at h
  linarith

omit [Fintype ι] in
theorem lt_add_diag {b : ι → ℝ} {t t' : ℝ} (h : t' < t) (i : ι) :
    (b + diag t' : ι → ℝ) i < (b + diag t : ι → ℝ) i := by
  show b i + t' < b i + t; linarith

omit [Fintype ι] in
/-- `rayT` is a down-set of `[0,1]`. -/
theorem mem_rayT_of_le (hm : MonotonePref R) (hR : SpaciousPref R) {b v : ι → ℝ} (hb : 0 ≤ b)
    (hv : 0 ≤ v) {t t' : ℝ} (ht : t ∈ rayT R b v) (h0 : 0 ≤ t') (hle : t' ≤ t) :
    t' ∈ rayT R b v := by
  refine ⟨⟨h0, hle.trans ht.1.2⟩, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact hR.trans _ _ _ hv (add_diag_nonneg hb (h0.trans hle)) (add_diag_nonneg hb h0) ht.2
      (hm _ _ (add_diag_nonneg hb h0) (lt_add_diag hlt))
  · rw [heq]; exact ht.2

omit [Fintype ι] in
/-- The ray utility is weakly order-preserving. -/
theorem rayU_le_rayU (hR : SpaciousPref R) {b x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (h : P R y x) : rayU R b x ≤ rayU R b y := by
  rcases (rayT R b x).eq_empty_or_nonempty with he | hne
  · rw [rayU, he, Real.sSup_empty]; exact rayU_nonneg
  · exact csSup_le_csSup bddAbove_rayT hne fun t ht =>
      ⟨ht.1, hR.trans _ _ _ hy hx (add_diag_nonneg hb ht.1.1) h ht.2⟩

omit [Fintype ι] in
theorem isOpen_strictUpper (hR : SpaciousPref R) {c : ι → ℝ} (hc : 0 ≤ c) :
    IsOpen {z : ι → ℝ | P R (posVec z) c} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h := (continuous_posVec.tendsto z).eventually
    (hR.upper_open c _ hc (posVec_nonneg z) hz)
  filter_upwards [h] with w hw using hw (posVec_nonneg w)

omit [Fintype ι] in
theorem isOpen_strictLower (hR : SpaciousPref R) {c : ι → ℝ} (hc : 0 ≤ c) :
    IsOpen {z : ι → ℝ | P R c (posVec z)} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h := (continuous_posVec.tendsto z).eventually
    (hR.lower_open c _ hc (posVec_nonneg z) hz)
  filter_upwards [h] with w hw using hw (posVec_nonneg w)

omit [Fintype ι] in
/-- **The ray utility is continuous.** Lower semicontinuity comes from open strict
upper sets, upper semicontinuity from spaciousness. -/
theorem continuous_rayU (hm : MonotonePref R) (hR : SpaciousPref R) {b : ι → ℝ} (hb : 0 ≤ b) :
    Continuous fun z => rayU R b (posVec z) := by
  refine continuous_of_levels (fun z => rayU_nonneg) (fun s hs => ?_) fun s hs => ?_
  · have hopen : IsOpen {z : ι → ℝ | s < rayU R b (posVec z)} := by
      have : {z : ι → ℝ | s < rayU R b (posVec z)} =
          ⋃ t ∈ Ioc s 1, {z | P R (posVec z) (b + diag t)} := by
        ext z
        simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
        constructor
        · intro h
          obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (rayT_nonempty hs h) h
          exact ⟨t, ⟨hst, ht.1.2⟩, ht.2⟩
        · rintro ⟨t, ⟨hst, ht1⟩, hP⟩
          exact lt_of_lt_of_le hst (le_rayU ⟨⟨hs.trans hst.le, ht1⟩, hP⟩)
      rw [this]
      exact isOpen_biUnion fun t ht => isOpen_strictUpper hR (add_diag_nonneg hb (hs.trans ht.1.le))
    have : {z : ι → ℝ | rayU R b (posVec z) ≤ s} = {z | s < rayU R b (posVec z)}ᶜ := by
      ext z; simp [not_lt]
    rw [this]
    exact hopen.isClosed_compl
  · rcases hs.eq_or_lt with h0 | hpos
    · have : {z : ι → ℝ | s ≤ rayU R b (posVec z)} = univ :=
        eq_univ_of_forall fun z => by rw [← h0]; exact rayU_nonneg
      rw [this]; exact isClosed_univ
    by_cases h1 : 1 < s
    · have : {z : ι → ℝ | s ≤ rayU R b (posVec z)} = ∅ :=
        eq_empty_of_forall_notMem fun z hz => by
          have := rayU_le_one (R := R) (b := b) (v := posVec z)
          simp only [mem_ofPred_eq] at hz
          linarith
      rw [this]; exact isClosed_empty
    have h1 : s ≤ 1 := not_lt.1 h1
    have : {z : ι → ℝ | s ≤ rayU R b (posVec z)} =
        ⋂ t ∈ Ico 0 s, posVec ⁻¹' closure {w | 0 ≤ w ∧ P R w (b + diag t)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      constructor
      · intro h t ht
        obtain ⟨t', ht', htt'⟩ :=
          exists_lt_of_lt_csSup (rayT_nonempty le_rfl (lt_of_lt_of_le hpos h)) (lt_of_lt_of_le ht.2 h)
        exact subset_closure
          ⟨posVec_nonneg z, (mem_rayT_of_le hm hR hb (posVec_nonneg z) ht' ht.1 htt'.le).2⟩
      · intro h
        have hmem : ∀ t ∈ Ico (0 : ℝ) s, t ∈ rayT R b (posVec z) := fun t ht => by
          obtain ⟨t', htt', ht's⟩ := exists_between ht.2
          refine ⟨⟨ht.1, (ht.2.trans_le h1).le⟩, ?_⟩
          exact hR.spacious _ _ _ (add_diag_nonneg hb ht.1)
            (add_diag_nonneg hb (ht.1.trans htt'.le)) (posVec_nonneg z)
            (hm _ _ (add_diag_nonneg hb ht.1) (lt_add_diag htt'))
            (h t' ⟨ht.1.trans htt'.le, ht's⟩)
        by_contra hlt
        have hlt' := not_le.1 hlt
        have hm0 : max 0 (rayU R b (posVec z)) < s := max_lt hpos hlt'
        have hl := le_max_left 0 (rayU R b (posVec z))
        have hr := le_max_right 0 (rayU R b (posVec z))
        have hT := le_rayU (hmem ((max 0 (rayU R b (posVec z)) + s) / 2)
          ⟨by linarith, by linarith⟩)
        linarith
    rw [this]
    exact isClosed_biInter fun t _ => isClosed_closure.preimage continuous_posVec

omit [Fintype ι] in
/-- A strictly preferred point stays strictly preferred after a small move up the
diagonal. -/
theorem exists_pos_ray (hR : SpaciousPref R) {c v : ι → ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (h : P R c v) : ∃ t ∈ Ioo (0 : ℝ) 1, P R c (v + diag t) := by
  have hcont : Continuous fun t : ℝ => v + diag t := continuous_const.add continuous_diag
  have h0 : v + diag 0 = v := by funext i; simp [diag]
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at ht
  obtain ⟨t, hP, htI⟩ :=
    ((ht.eventually (hR.lower_open c v hc hv h)).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨t, htI, hP (add_diag_nonneg hv htI.1.le)⟩

/-- The base points: the positive parts of a dense sequence. -/
def pelegBase (n : ℕ) : ι → ℝ := posVec (denseSeq (ι → ℝ) n)

/-- **Separation**: if `x ≻ y` some base point separates them. -/
theorem exists_rayU_sep (hm : MonotonePref R) (hR : SpaciousPref R) {x y : ι → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : P R x y) :
    ∃ n, rayU R (pelegBase n) y < rayU R (pelegBase n) x := by
  set O : Set (ι → ℝ) := (⋂ i, {z | y i < z i}) ∩ {z | P R x (posVec z)} with hO
  have hOo : IsOpen O := (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_strictLower hR hx)
  obtain ⟨δ, hδ, hPδ⟩ := exists_pos_ray hR hx hy h
  have hyδ : 0 ≤ y + diag δ := add_diag_nonneg hy hδ.1.le
  have hzO : y + diag δ ∈ O := by
    refine ⟨mem_iInter.2 fun i => ?_, ?_⟩
    · show y i < y i + δ; linarith [hδ.1]
    · show P R x (posVec (y + diag δ)); rw [posVec_of_nonneg hyδ]; exact hPδ
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (ι → ℝ)).exists_mem_open hOo ⟨_, hzO⟩
  have hd : ∀ i, y i < denseSeq (ι → ℝ) n i := fun i => mem_iInter.1 hn.1 i
  have hd0 : 0 ≤ denseSeq (ι → ℝ) n := fun i => (hy i).trans (hd i).le
  have hb : pelegBase n = denseSeq (ι → ℝ) n := posVec_of_nonneg hd0
  have hxb : P R x (pelegBase n) := by
    have := hn.2; simp only [mem_ofPred_eq] at this; rw [hb]; rwa [posVec_of_nonneg hd0] at this
  refine ⟨n, ?_⟩
  have hy0 : rayU R (pelegBase n) y = 0 := by
    have : rayT R (pelegBase n) y = ∅ := eq_empty_of_forall_notMem fun t ht => by
      have hgt := hm y (pelegBase n + diag t) hy fun i => by
        show y i < pelegBase n i + t; rw [hb]; linarith [hd i, ht.1.1]
      exact hgt.2 ht.2.1
    rw [rayU, this, Real.sSup_empty]
  obtain ⟨t, ht, hP⟩ := exists_pos_ray hR hx (posVec_nonneg _) hxb
  rw [hy0]
  exact lt_of_lt_of_le ht.1 (le_rayU ⟨⟨ht.1.le, ht.2.le⟩, hP⟩)

/-- **Peleg's utility** `x ↦ ∑ₙ 2⁻ⁿ rayU R bₙ (x⁺)`. -/
def pelegFun (R : (ι → ℝ) → (ι → ℝ) → Prop) (z : ι → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * rayU R (pelegBase n) (posVec z)

theorem summable_pelegTerms (R : (ι → ℝ) → (ι → ℝ) → Prop) (z : ι → ℝ) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * rayU R (pelegBase n) z :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) rayU_nonneg)
    (fun _ => mul_le_of_le_one_right (by positivity) rayU_le_one)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem continuous_pelegFun (hm : MonotonePref R) (hR : SpaciousPref R) :
    Continuous (pelegFun R) := by
  refine continuous_tsum (fun n => continuous_const.mul
    (continuous_rayU hm hR (posVec_nonneg _)))
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) fun n z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) rayU_nonneg)]
  exact mul_le_of_le_one_right (by positivity) rayU_le_one

/-- **Peleg's theorem** (on the orthant, under monotonicity): the utility is
strictly order-preserving for the strict preference. -/
theorem pelegFun_lt (hm : MonotonePref R) (hR : SpaciousPref R) {x y : ι → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : P R y x) : pelegFun R x < pelegFun R y := by
  obtain ⟨n, hn⟩ := exists_rayU_sep hm hR hy hx h
  unfold pelegFun
  rw [posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact Summable.tsum_lt_tsum (i := n)
    (fun k => mul_le_mul_of_nonneg_left (rayU_le_rayU hR hx hy (posVec_nonneg _) h)
      (by positivity))
    (mul_lt_mul_of_pos_left hn (by positivity)) (summable_pelegTerms R x)
    (summable_pelegTerms R y)

/-- Peleg's utility as a continuous map. -/
def pelegUtil (hm : MonotonePref R) (hR : SpaciousPref R) : C(ι → ℝ, ℝ) :=
  ⟨pelegFun R, continuous_pelegFun hm hR⟩

theorem pelegUtil_apply (hm : MonotonePref R) (hR : SpaciousPref R) (z : ι → ℝ) :
    pelegUtil hm hR z = pelegFun R z := rfl

/-- **Existence of a continuous strictly order-preserving utility.** -/
theorem exists_continuous_orderPreserving (hm : MonotonePref R) (hR : SpaciousPref R) :
    ∃ u : C(ι → ℝ, ℝ), ∀ x y, 0 ≤ x → 0 ≤ y → P R y x → u x < u y :=
  ⟨pelegUtil hm hR, fun _ _ hx hy h => pelegFun_lt hm hR hx hy h⟩

/-! ### Measurable dependence on the trader -/

omit [Fintype ι] in
theorem measurableSet_P {Ω : Type*} [MeasurableSpace Ω] {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | R a x y}) {x y : ι → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : MeasurableSet {a | P (R a) x y} :=
  (hR x y hx hy).inter (hR y x hy hx).compl

omit [Fintype ι] in
theorem measurable_rayU {Ω : Type*} [MeasurableSpace Ω] {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (hm : ∀ a, MonotonePref (R a)) (hsp : ∀ a, SpaciousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | P (R a) x y}) {b v : ι → ℝ} (hb : 0 ≤ b)
    (hv : 0 ≤ v) : Measurable fun a => rayU (R a) b v := by
  refine measurable_of_Ioi fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · have : (fun a => rayU (R a) b v) ⁻¹' Ioi s = univ :=
      eq_univ_of_forall fun a => lt_of_lt_of_le hs rayU_nonneg
    rw [this]; exact MeasurableSet.univ
  · have : (fun a => rayU (R a) b v) ⁻¹' Ioi s =
        ⋃ q : ℚ, {a | (s < (q : ℝ) ∧ (q : ℝ) ≤ 1) ∧ P (R a) v (b + diag (q : ℝ))} := by
      ext a
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (rayT_nonempty hs h) h
        obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
        exact ⟨q, ⟨hsq, hqt.le.trans ht.1.2⟩,
          (mem_rayT_of_le (hm a) (hsp a) hb hv ht (hs.trans hsq.le) hqt.le).2⟩
      · rintro ⟨q, ⟨hsq, hq1⟩, hP⟩
        exact lt_of_lt_of_le hsq (le_rayU ⟨⟨hs.trans hsq.le, hq1⟩, hP⟩)
    rw [this]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : s < (q : ℝ) ∧ (q : ℝ) ≤ 1
    · simp only [hq, true_and]
      exact hR _ _ hv (add_diag_nonneg hb (hs.trans hq.1.le))
    · simp only [hq, false_and, ofPred_false]
      exact MeasurableSet.empty

/-- **Measurability**: if `{a | x ≻ₐ y}` is measurable for all bundles `x, y ≥ 0`,
Peleg's utilities form a measurable map into `C(ℝ^ι, ℝ)`. -/
theorem measurable_pelegUtil {Ω : Type*} [MeasurableSpace Ω]
    {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop} (hm : ∀ a, MonotonePref (R a))
    (hsp : ∀ a, SpaciousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | P (R a) x y}) :
    Measurable fun a => pelegUtil (hm a) (hsp a) := by
  refine DistExistence.measurable_continuousMap_of_eval fun z => ?_
  simp only [pelegUtil_apply, pelegFun]
  have hterm : ∀ n, Measurable fun a => (1 / 2 : ℝ) ^ n * rayU (R a) (pelegBase n) (posVec z) :=
    fun n => measurable_const.mul
      (measurable_rayU hm hsp hR (posVec_nonneg _) (posVec_nonneg z))
  refine measurable_of_tendsto_metrizable (f := fun N a => ∑ n ∈ Finset.range N,
    (1 / 2 : ℝ) ^ n * rayU (R a) (pelegBase n) (posVec z))
    (fun N => Finset.measurable_sum _ fun n _ => hterm n) ?_
  exact tendsto_pi_nhds.2 fun a => (summable_pelegTerms (R a) (posVec z)).hasSum.tendsto_sum_nat

end Peleg

namespace DistExistence

variable {ι : Type*} [Fintype ι]

/-- **A special case of Schmeidler (1969), with derived utilities.** On a finite
nonatomic population, let each trader's strict preference be strongly monotone
and spacious (`SpaciousPref`: transitive, open upper and lower contour sets,
Peleg's spaciousness), with `{a | x ≻ₐ y}` measurable; endowments are
measurable, integrable, with `∫ e ≫ 0`. No completeness and no utility are
assumed (spaciousness is not in Schmeidler's hypotheses). Then an equilibrium in maximal
elements exists at `p ≫ 0`, and it is in the core. -/
theorem pelegEconomy_exists_maxEquilibrium [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (hsm : ∀ a, StronglyMonotone (R a)) (hsp : ∀ a, SpaciousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | P (R a) x y})
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    ∃ p x, PositivePrices p ∧ (prefEconomy μ R he0 hei).IsMaxEquilibrium p x ∧
      (prefEconomy μ R he0 hei).InCore x := by
  have hm : ∀ a, MonotonePref (R a) := fun a => (hsm a).monotonePref
  refine prefEconomy_exists_maxEquilibrium hμ (u := fun a => pelegUtil (hm a) (hsp a))
    (measurable_pelegUtil hm hsp hR) (fun a => ?_)
    (fun a x y hx hy hP => pelegFun_lt (hm a) (hsp a) hx hy hP) he he0 hei hagg
  intro x y hx hxy hne
  have hlt := pelegFun_lt (hm a) (hsp a) hx (hx.trans hxy) (hsm a x y hx hxy hne)
  exact ⟨hlt.le, not_le.2 hlt⟩

/-! ### Witness: Bewley's strict unanimity -/

/-- **Strict unanimity** (Bewley 2002): `y ≻ x` iff every `v_k` strictly increases;
`x ≿ y` means "not strictly unanimously worse". -/
def strictUnanimity {κ : Type*} (v : κ → (ι → ℝ) → ℝ) (x y : ι → ℝ) : Prop :=
  ¬ ∀ k, v k x < v k y

omit [Fintype ι] in
theorem P_strictUnanimity {κ : Type*} [Nonempty κ] {v : κ → (ι → ℝ) → ℝ} {x y : ι → ℝ} :
    P (strictUnanimity v) y x ↔ ∀ k, v k x < v k y := by
  unfold P strictUnanimity
  constructor
  · rintro ⟨-, h⟩; exact not_not.1 h
  · intro h
    refine ⟨fun h' => ?_, not_not.2 h⟩
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact lt_asymm (h k) (h' k)

omit [Fintype ι] in
theorem spaciousPref_strictUnanimity {κ : Type*} [Finite κ] [Nonempty κ]
    {v : κ → (ι → ℝ) → ℝ} (hv : ∀ k, Continuous (v k)) : SpaciousPref (strictUnanimity v) where
  trans _ _ _ _ _ _ h1 h2 := P_strictUnanimity.2 fun k =>
    (P_strictUnanimity.1 h2 k).trans (P_strictUnanimity.1 h1 k)
  upper_open _ w _ _ h := (Filter.eventually_all.2 fun k =>
    ((hv k).tendsto w).eventually (lt_mem_nhds (P_strictUnanimity.1 h k))).mono
      fun _ hw _ => P_strictUnanimity.2 hw
  lower_open _ w _ _ h := (Filter.eventually_all.2 fun k =>
    ((hv k).tendsto w).eventually (gt_mem_nhds (P_strictUnanimity.1 h k))).mono
      fun _ hw _ => P_strictUnanimity.2 hw
  spacious _ y _ _ _ _ hyx hz := P_strictUnanimity.2 fun k =>
    lt_of_lt_of_le (P_strictUnanimity.1 hyx k)
      (closure_minimal (s := {w : ι → ℝ | 0 ≤ w ∧ P (strictUnanimity v) w y}) (fun _ hw => (P_strictUnanimity.1 hw.2 k).le)
        (isClosed_le continuous_const (hv k)) hz)

omit [Fintype ι] in
theorem stronglyMonotone_strictUnanimity {κ : Type*} [Nonempty κ] {v : κ → (ι → ℝ) → ℝ}
    (hsm : ∀ k, StronglyMonotone (prefOf (v k))) : StronglyMonotone (strictUnanimity v) :=
  fun x y hx hxy hne => P_strictUnanimity.2 fun k => not_le.1 (hsm k x y hx hxy hne).2

omit [Fintype ι] in
theorem measurableSet_strictUnanimity {κ : Type*} [Countable κ] {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → κ → (ι → ℝ) → ℝ} (hv : ∀ k x, Measurable fun a => v a k x) (x y : ι → ℝ) :
    MeasurableSet {a | strictUnanimity (v a) x y} := by
  have : {a | strictUnanimity (v a) x y} = (⋂ k, {a | v a k x < v a k y})ᶜ := by
    ext a; simp [strictUnanimity]
  rw [this]
  exact (MeasurableSet.iInter fun k => measurableSet_lt (hv k x) (hv k y)).compl

/-- **The witness strict preference is genuinely incomplete**: no complete,
transitive relation agrees with it on the orthant (`(1,0)` and `(0,1)`, and
`(0,1)` and `(5/4,1/4)`, are incomparable, yet `(5/4,1/4) ≻ (1,0)`). -/
theorem not_rational_strictUnanimity_bwV (a : ℝ) :
    ¬ ∃ R' : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop, Rational R' ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → (P R' x y ↔ P (strictUnanimity fun k => ⇑(bwV a k)) x y) := by
  rintro ⟨R', hr, hiff⟩
  have ht := (jumpType a).2.1
  have key : ∀ A B, ¬ P R' B A → R' A B := fun A B h =>
    by_contra fun hn => h ⟨(hr.complete A B).resolve_left hn, hn⟩
  have hX : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i => by fin_cases i <;> norm_num
  have hY : (0 : Fin 2 → ℝ) ≤ ![0, 1] := fun i => by fin_cases i <;> norm_num
  have hZ : (0 : Fin 2 → ℝ) ≤ ![5 / 4, 1 / 4] := fun i => by fin_cases i <;> norm_num
  have hYX : ¬ P R' ![0, 1] ![1, 0] := fun h => by
    have := P_strictUnanimity.1 ((hiff _ _ hY hX).1 h) 0
    simp [bwV, bwV0] at this
    linarith
  have hZY : ¬ P R' ![5 / 4, 1 / 4] ![0, 1] := fun h => by
    have := P_strictUnanimity.1 ((hiff _ _ hZ hY).1 h) 1
    simp [bwV, bwV1] at this
    linarith
  have hZX : P R' ![5 / 4, 1 / 4] ![1, 0] := (hiff _ _ hZ hX).2 (P_strictUnanimity.2 fun k => by
    fin_cases k
    · simp [bwV, bwV0]; nlinarith
    · simp [bwV, bwV1]; norm_num)
  exact hZX.2 (hr.trans (key _ _ hYX) (key _ _ hZY))

/-- **Witness**: traders `a ∈ [0,1]` with Bewley's strict-unanimity preference
for `(2 + fract (2a)) x₀ + x₁` and `x₀ + 2 x₁` (incomplete, see
`not_rational_strictUnanimity_bwV`), owning `-log a` of each good: the derived
utilities give an equilibrium in maximal elements at `p ≫ 0`, in the core. The
sum of the two utilities would also do; the witness certifies that the
hypotheses hold for an incomplete preference. -/
theorem peleg_witness :
    ∃ p x, PositivePrices p ∧
      (prefEconomy (volume.restrict (Icc (0 : ℝ) 1))
        (fun a => strictUnanimity fun k => ⇑(bwV a k))
        (fun a => logCharC_nonneg a) integrable_logCharC).IsMaxEquilibrium p x ∧
      (prefEconomy (volume.restrict (Icc (0 : ℝ) 1))
        (fun a => strictUnanimity fun k => ⇑(bwV a k))
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x :=
  pelegEconomy_exists_maxEquilibrium (e := fun a => (logCharC a).2)
    Lyapunov.nonatomic_volume_Icc
    (fun a => stronglyMonotone_strictUnanimity (stronglyMonotone_bwV a))
    (fun a => spaciousPref_strictUnanimity fun k => (bwV a k).continuous)
    (fun x y hx hy => measurableSet_P (fun x y _ _ => measurableSet_strictUnanimity
      (fun k x => (ContinuousMap.measurable_eval x).comp (measurable_bwV k)) x y) hx hy)
    measurable_logEndowC (fun a => logCharC_nonneg a) integrable_logCharC
    fun i => by rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
