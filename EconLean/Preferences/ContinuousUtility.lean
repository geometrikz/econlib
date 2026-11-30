/-
# Continuous utility for continuous monotone preferences (MWG Prop. 3.C.1)

A rational, continuous, strongly monotone preference relation on `ℝ^ι₊` is
represented by a continuous utility. The construction is Mas-Colell–Whinston–
Green's: the utility of `x` is the unique `t ≥ 0` with `x ∼ t·𝟙` on the
diagonal (`diagUtility`).

The parametric version is the bridge from preference relations to the
utility-family hypotheses of the Aumann files: if a family `R t` of such
preferences, indexed by a topological space `K`, has a closed graph
`{(t, x, y) | x, y ≥ 0, x ≿ₜ y}` (for complete, strongly monotone families this
is continuity of `t ↦ R t` in Hildenbrand's topology of closed convergence;
in general a closed graph is only the upper half of it), then `(t, x) ↦ u_{R t}(x⁺)` is jointly
continuous.

## Main results

* `diagUtility_spec`: `x ∼ diagUtility R x · 𝟙`.
* `R_iff_diagUtility_le`: `diagUtility R` represents `R` on `ℝ^ι₊`.
* `exists_continuous_utility` (MWG 3.C.1): a rational, continuous, monotone
  (`MonotonePref`: `y ≫ x ⇒ y ≻ x`) preference has a continuous
  representation. Covers Cobb–Douglas (`cobbDouglas_*` witnesses).
* `continuous_diagUtility_family`: joint continuity for a closed-graph family;
  `exists_utility_family` packages it for the Aumann files.
* `stronglyMonotone_prefOf_diagUtility`: the represented preference is
  strongly monotone.
* Witness `diagUtility_linear`: for `x₀ + x₁` the canonical utility is
  `(x₀ + x₁)/2`.
-/
module

public import EconLean.GE.SecondWelfare

@[expose] public section

noncomputable section

namespace Econ

open Set Topology Filter

variable {ι : Type*} [Fintype ι]

/-- The diagonal bundle `t·𝟙`. -/
def diag (t : ℝ) : ι → ℝ := fun _ => t

/-- The coordinatewise positive part of a bundle. -/
def posVec (x : ι → ℝ) : ι → ℝ := fun i => max 0 (x i)

omit [Fintype ι] in
theorem continuous_diag : Continuous (diag (ι := ι)) := continuous_pi fun _ => continuous_id

omit [Fintype ι] in
theorem continuous_posVec : Continuous (posVec (ι := ι)) := by unfold posVec; fun_prop

omit [Fintype ι] in
theorem posVec_nonneg (x : ι → ℝ) : 0 ≤ posVec x := fun _ => le_max_left _ _

omit [Fintype ι] in
theorem posVec_of_nonneg {x : ι → ℝ} (hx : 0 ≤ x) : posVec x = x :=
  funext fun i => max_eq_right (hx i)

omit [Fintype ι] in
theorem diag_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (diag t : ι → ℝ) := fun _ => ht

/-- **The canonical (diagonal) utility**: the least `t ≥ 0` with `t·𝟙 ≿ x`. -/
def diagUtility (R : (ι → ℝ) → (ι → ℝ) → Prop) (x : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ R (diag t) x}

variable {R : (ι → ℝ) → (ι → ℝ) → Prop}

/-- `R` is **monotone** (MWG Def. 3.B.2): on the orthant, a bundle with strictly
more of every good is strictly preferred. Weaker than strong monotonicity; it
allows Cobb–Douglas and Leontief preferences on the boundary. It cannot hold
when `ι` is empty (it would give `0 ≻ 0`). -/
def MonotonePref (R : (ι → ℝ) → (ι → ℝ) → Prop) : Prop :=
  ∀ x y, 0 ≤ x → (∀ i, x i < y i) → P R y x

omit [Fintype ι] in
/-- Strong monotonicity implies monotonicity. -/
theorem StronglyMonotone.monotonePref [Nonempty ι] (hm : StronglyMonotone R) :
    MonotonePref R := fun x y hx hxy =>
  hm x y hx (fun i => (hxy i).le) fun he =>
    (hxy (Classical.arbitrary ι)).ne (congrFun he _)

/-- Under continuity and monotonicity, every bundle of the orthant is weakly
preferred to `0`. -/
theorem R_zero_of_monotone (hm : MonotonePref R) (hc : ContinuousPref R) {x : ι → ℝ}
    (hx : 0 ≤ x) : R x 0 := by
  have hS := (hc 0 le_rfl).1
  have hlim : Tendsto (fun n : ℕ => x + diag (1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
    have : Tendsto (fun n : ℕ => (diag (1 / ((n : ℝ) + 1)) : ι → ℝ)) atTop (𝓝 (diag 0)) :=
      (continuous_diag.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_const_nhds (x := x) |>.add this
    have h0 : (diag 0 : ι → ℝ) = 0 := rfl
    rwa [h0, add_zero] at h2
  have hmem := hS.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨fun i => by
      have hxi : (0 : ℝ) ≤ x i := hx i
      show (0 : ℝ) ≤ x i + 1 / ((n : ℝ) + 1)
      linarith, (hm 0 _ le_rfl fun i => ?_).1⟩
    have hxi : (0 : ℝ) ≤ x i := hx i
    show (0 : ℝ) < x i + 1 / ((n : ℝ) + 1)
    linarith)
  exact hmem.2

omit [Fintype ι] in
/-- A strongly monotone rational preference weakly prefers larger bundles. -/
theorem R_of_le (h : Rational R) (hm : StronglyMonotone R) {x y : ι → ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : R y x := by
  rcases eq_or_ne x y with rfl | hne
  · exact h.refl x
  · exact (hm x y hx hxy hne).1

omit [Fintype ι] in
/-- On the diagonal, more is better. -/
theorem R_diag_iff (h : Rational R) (hm : MonotonePref R) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : R (diag t) (diag s) ↔ s ≤ t := by
  constructor
  · intro hR
    by_contra hlt
    push Not at hlt
    exact (hm (diag t) (diag s) (diag_nonneg ht) fun _ => hlt).2 hR
  · intro hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact h.refl _
    · exact (hm (diag s) (diag t) (diag_nonneg hs) fun _ => hlt).1

/-- **Every bundle is indifferent to a point of the diagonal** (intermediate
value argument on `[0, ∑ xᵢ + 1]`). -/
theorem exists_indiff_diag (h : Rational R) (hm : MonotonePref R) (hc : ContinuousPref R)
    {x : ι → ℝ} (hx : 0 ≤ x) : ∃ t, 0 ≤ t ∧ R (diag t) x ∧ R x (diag t) := by
  set M : ℝ := ∑ i, x i + 1 with hM
  have hM0 : 0 ≤ M := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hx i
    linarith
  have hxM : ∀ i, x i < (diag M : ι → ℝ) i := fun i => by
    have := Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
    show x i < ∑ i, x i + 1
    linarith
  set A : Set ℝ := diag ⁻¹' {y : ι → ℝ | 0 ≤ y ∧ R y x} with hA
  set B : Set ℝ := diag ⁻¹' {y : ι → ℝ | 0 ≤ y ∧ R x y} with hB
  have hAc : IsClosed A := (hc x hx).1.preimage continuous_diag
  have hBc : IsClosed B := (hc x hx).2.preimage continuous_diag
  obtain ⟨t, ht, htA, htB⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc A B hAc hBc
    (fun r hr => (h.complete (diag r) x).elim (fun h1 => Or.inl ⟨diag_nonneg hr.1, h1⟩)
      fun h2 => Or.inr ⟨diag_nonneg hr.1, h2⟩)
    ⟨M, ⟨hM0, le_rfl⟩, diag_nonneg hM0, (hm x (diag M) hx hxM).1⟩
    ⟨0, ⟨le_rfl, hM0⟩, diag_nonneg le_rfl, R_zero_of_monotone hm hc hx⟩
  exact ⟨t, ht.1, htA.2, htB.2⟩

/-- **The canonical utility**: `x ∼ u(x)·𝟙` with `u(x) ≥ 0`. -/
theorem diagUtility_spec (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) {x : ι → ℝ} (hx : 0 ≤ x) :
    0 ≤ diagUtility R x ∧ R (diag (diagUtility R x)) x ∧ R x (diag (diagUtility R x)) := by
  obtain ⟨t, ht, h1, h2⟩ := exists_indiff_diag h hm hc hx
  have hset : {s : ℝ | 0 ≤ s ∧ R (diag s) x} = Ici t := by
    ext s
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hs, hR⟩
      exact (R_diag_iff h hm ht hs).1 (h.trans hR h2)
    · intro hts
      exact ⟨ht.trans hts, h.trans ((R_diag_iff h hm ht (ht.trans hts)).2 hts) h1⟩
  have hu : diagUtility R x = t := by rw [diagUtility, hset, csInf_Ici]
  rw [hu]
  exact ⟨ht, h1, h2⟩

/-- **`diagUtility R` represents `R` on the nonnegative orthant.** -/
theorem R_iff_diagUtility_le (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R x y ↔ diagUtility R y ≤ diagUtility R x := by
  obtain ⟨hx0, hx1, hx2⟩ := diagUtility_spec h hm hc hx
  obtain ⟨hy0, hy1, hy2⟩ := diagUtility_spec h hm hc hy
  rw [← R_diag_iff h hm hy0 hx0]
  exact ⟨fun hR => h.trans hx1 (h.trans hR hy2), fun hR => h.trans hx2 (h.trans hR hy1)⟩

/-- The canonical utility of a diagonal bundle is its level. -/
theorem diagUtility_diag (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) {s : ℝ} (hs : 0 ≤ s) : diagUtility R (diag s) = s := by
  obtain ⟨h0, h1, h2⟩ := diagUtility_spec h hm hc (diag_nonneg hs : (0 : ι → ℝ) ≤ diag s)
  exact le_antisymm ((R_diag_iff h hm h0 hs).1 h2) ((R_diag_iff h hm hs h0).1 h1)

/-- Level sets of the canonical utility as preference sets. -/
theorem diagUtility_le_iff (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) {y : ι → ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    diagUtility R y ≤ s ↔ R (diag s) y := by
  rw [R_iff_diagUtility_le h hm hc (diag_nonneg hs) hy, diagUtility_diag h hm hc hs]

theorem le_diagUtility_iff (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) {y : ι → ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    s ≤ diagUtility R y ↔ R y (diag s) := by
  rw [R_iff_diagUtility_le h hm hc hy (diag_nonneg hs), diagUtility_diag h hm hc hs]

/-- A function with closed sublevel and superlevel sets above `0`, and values
`≥ 0`, is continuous. -/
theorem continuous_of_levels {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hle : ∀ s, 0 ≤ s → IsClosed {a | f a ≤ s}) (hge : ∀ s, 0 ≤ s → IsClosed {a | s ≤ f a}) :
    Continuous f := by
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun s => ?_,
      upperSemicontinuous_iff_isClosed_preimage.2 fun s => ?_⟩
  · rcases lt_or_ge s 0 with hs | hs
    · convert isClosed_empty
      ext a
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hs (hf0 a)
    · exact hle s hs
  · rcases lt_or_ge s 0 with hs | hs
    · convert isClosed_univ
      ext a
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hs.le.trans (hf0 a)
    · exact hge s hs

/-- **MWG Prop. 3.C.1, monotone case** (the case MWG prove, via the diagonal).
A rational, continuous, monotone preference on `ℝ^ι₊` is represented by a
continuous utility function. Debreu's theorem drops monotonicity; that is not
formalized here. -/
theorem exists_continuous_utility (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ ∀ x y, 0 ≤ x → 0 ≤ y → (R x y ↔ u y ≤ u x) := by
  refine ⟨fun x => diagUtility R (posVec x), ?_, fun x y hx hy => ?_⟩
  · refine continuous_of_levels (fun x => (diagUtility_spec h hm hc (posVec_nonneg x)).1)
      (fun s hs => ?_) fun s hs => ?_
    · have : {x : ι → ℝ | diagUtility R (posVec x) ≤ s} =
          posVec ⁻¹' {y | 0 ≤ y ∧ R (diag s) y} := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, posVec_nonneg x, true_and]
        exact diagUtility_le_iff h hm hc (posVec_nonneg x) hs
      rw [this]
      exact (hc (diag s) (diag_nonneg hs)).2.preimage continuous_posVec
    · have : {x : ι → ℝ | s ≤ diagUtility R (posVec x)} =
          posVec ⁻¹' {y | 0 ≤ y ∧ R y (diag s)} := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, posVec_nonneg x, true_and]
        exact le_diagUtility_iff h hm hc (posVec_nonneg x) hs
      rw [this]
      exact (hc (diag s) (diag_nonneg hs)).1.preimage continuous_posVec
  · simp only [posVec_of_nonneg hx, posVec_of_nonneg hy]
    exact R_iff_diagUtility_le h hm hc hx hy

/-! ### Families of preferences -/

/-- A family with a closed graph consists of continuous preferences. -/
theorem continuousPref_of_isClosed_graph {K : Type*} [TopologicalSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2})
    (t : K) : ContinuousPref (R t) := by
  intro x hx
  constructor
  · have : {y : ι → ℝ | 0 ≤ y ∧ R t y x} = (fun y => (t, y, x)) ⁻¹'
        {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage]
      exact ⟨fun h => ⟨h.1, hx, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact hcl.preimage (by fun_prop)
  · have : {y : ι → ℝ | 0 ≤ y ∧ R t x y} = (fun y => (t, x, y)) ⁻¹'
        {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage]
      exact ⟨fun h => ⟨hx, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
    rw [this]
    exact hcl.preimage (by fun_prop)

/-- **Joint continuity of canonical utilities.** For a family of rational,
monotone preferences `R t` with closed graph, `(t, x) ↦ u_{R t}(x⁺)` is
jointly continuous. -/
theorem continuous_diagUtility_family {K : Type*} [TopologicalSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (h : ∀ t, Rational (R t))
    (hm : ∀ t, MonotonePref (R t))
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2}) :
    Continuous fun z : K × (ι → ℝ) => diagUtility (R z.1) (posVec z.2) := by
  have hc := continuousPref_of_isClosed_graph hcl
  refine continuous_of_levels (fun z => (diagUtility_spec (h z.1) (hm z.1) (hc z.1)
    (posVec_nonneg z.2)).1) (fun s hs => ?_) fun s hs => ?_
  · have : {z : K × (ι → ℝ) | diagUtility (R z.1) (posVec z.2) ≤ s} =
        (fun z : K × (ι → ℝ) => (z.1, diag s, posVec z.2)) ⁻¹'
        {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, diag_nonneg hs, posVec_nonneg z.2, true_and]
      exact diagUtility_le_iff (h z.1) (hm z.1) (hc z.1) (posVec_nonneg z.2) hs
    rw [this]
    exact hcl.preimage (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_posVec.comp continuous_snd)))
  · have : {z : K × (ι → ℝ) | s ≤ diagUtility (R z.1) (posVec z.2)} =
        (fun z : K × (ι → ℝ) => (z.1, posVec z.2, diag s)) ⁻¹'
        {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, diag_nonneg hs, posVec_nonneg z.2, true_and]
      exact le_diagUtility_iff (h z.1) (hm z.1) (hc z.1) (posVec_nonneg z.2) hs
    rw [this]
    exact hcl.preimage (continuous_fst.prodMk ((continuous_posVec.comp continuous_snd).prodMk
      continuous_const))

/-- The utility `x ↦ u_R(x⁺)` is strongly monotone (it represents `R` on the
orthant by `R_iff_diagUtility_le`). -/
theorem stronglyMonotone_prefOf_diagUtility [Nonempty ι] (h : Rational R)
    (hm : StronglyMonotone R) (hc : ContinuousPref R) :
    StronglyMonotone (prefOf fun x => diagUtility R (posVec x)) := by
  intro x y hx hxy hne
  have hy : 0 ≤ y := hx.trans hxy
  have hP := hm x y hx hxy hne
  have e1 := R_iff_diagUtility_le h hm.monotonePref hc hy hx
  have e2 := R_iff_diagUtility_le h hm.monotonePref hc hx hy
  simp only [P, prefOf, posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact ⟨e1.1 hP.1, fun h' => hP.2 (e2.2 h')⟩

/-- **Packaged family representation.** A family of rational, strongly
monotone preferences with closed graph has a jointly continuous family of
strongly monotone utilities representing it on the orthant. -/
theorem exists_utility_family [Nonempty ι] {K : Type*} [TopologicalSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (h : ∀ t, Rational (R t))
    (hm : ∀ t, StronglyMonotone (R t))
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2}) :
    ∃ U : K → (ι → ℝ) → ℝ, Continuous (Function.uncurry U) ∧
      (∀ t, StronglyMonotone (prefOf (U t))) ∧
      ∀ t x y, 0 ≤ x → 0 ≤ y → (R t x y ↔ U t y ≤ U t x) := by
  have hc := continuousPref_of_isClosed_graph hcl
  refine ⟨fun t x => diagUtility (R t) (posVec x),
    continuous_diagUtility_family h (fun t => (hm t).monotonePref) hcl,
    fun t => stronglyMonotone_prefOf_diagUtility (h t) (hm t) (hc t), fun t x y hx hy => ?_⟩
  simp only [posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact R_iff_diagUtility_le (h t) (hm t).monotonePref (hc t) hx hy

/-- The utility `x ↦ u_R(x⁺)` of a monotone preference is monotone. -/
theorem monotonePref_prefOf_diagUtility (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) : MonotonePref (prefOf fun x => diagUtility R (posVec x)) := by
  intro x y hx hxy
  have hy : 0 ≤ y := fun i => (hx i).trans (hxy i).le
  have hP := hm x y hx hxy
  have e1 := R_iff_diagUtility_le h hm hc hy hx
  have e2 := R_iff_diagUtility_le h hm hc hx hy
  simp only [P, prefOf, posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact ⟨e1.1 hP.1, fun h' => hP.2 (e2.2 h')⟩

/-- **Family representation under monotonicity.** -/
theorem exists_utility_family_of_monotone {K : Type*} [TopologicalSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (h : ∀ t, Rational (R t))
    (hm : ∀ t, MonotonePref (R t))
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2}) :
    ∃ U : K → (ι → ℝ) → ℝ, Continuous (Function.uncurry U) ∧
      (∀ t, MonotonePref (prefOf (U t))) ∧
      ∀ t x y, 0 ≤ x → 0 ≤ y → (R t x y ↔ U t y ≤ U t x) := by
  have hc := continuousPref_of_isClosed_graph hcl
  refine ⟨fun t x => diagUtility (R t) (posVec x), continuous_diagUtility_family h hm hcl,
    fun t => monotonePref_prefOf_diagUtility (h t) (hm t) (hc t), fun t x y hx hy => ?_⟩
  simp only [posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact R_iff_diagUtility_le (h t) (hm t) (hc t) hx hy

/-! ### Witness -/

/-- **Witness**: for the linear preference `x₀ + x₁` on two goods, the
canonical utility is `(x₀ + x₁)/2`. -/
theorem diagUtility_linear {x : Fin 2 → ℝ} (hx : 0 ≤ x) :
    diagUtility (prefOf fun y : Fin 2 → ℝ => y 0 + y 1) x = (x 0 + x 1) / 2 := by
  have hu : Continuous fun y : Fin 2 → ℝ => y 0 + y 1 := by fun_prop
  have h := (represents_prefOf fun y : Fin 2 → ℝ => y 0 + y 1).rational
  have hm : StronglyMonotone (prefOf fun y : Fin 2 → ℝ => y 0 + y 1) := by
    intro a b _ hab hne
    have hlt : a 0 + a 1 < b 0 + b 1 := by
      by_contra hle
      push Not at hle
      apply hne
      have h0 := hab 0
      have h1 := hab 1
      funext i
      fin_cases i
      · show a 0 = b 0
        linarith
      · show a 1 = b 1
        linarith
    exact ⟨hlt.le, not_le.2 hlt⟩
  obtain ⟨h0, h1, h2⟩ := diagUtility_spec h hm.monotonePref (continuousPref_prefOf hu) hx
  simp only [prefOf, diag] at h1 h2
  linarith

/-- The Cobb–Douglas preference `x₀ x₁` on two goods. -/
def cobbDouglasRel : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := prefOf fun y => y 0 * y 1

/-- **Witness**: Cobb–Douglas is monotone. -/
theorem monotonePref_cobbDouglas : MonotonePref cobbDouglasRel := by
  intro x y hx hxy
  have h0 : (0 : ℝ) ≤ x 0 := hx 0
  have h1 : (0 : ℝ) ≤ x 1 := hx 1
  have hlt : x 0 * x 1 < y 0 * y 1 := by
    have hy1 : 0 < y 1 := lt_of_le_of_lt h1 (hxy 1)
    calc x 0 * x 1 ≤ x 0 * y 1 := mul_le_mul_of_nonneg_left (hxy 1).le h0
      _ < y 0 * y 1 := mul_lt_mul_of_pos_right (hxy 0) hy1
  exact ⟨hlt.le, not_le.2 hlt⟩

/-- Cobb–Douglas is **not strongly monotone**: `(1, 0)` is no better than `0`. -/
theorem not_stronglyMonotone_cobbDouglas : ¬ StronglyMonotone cobbDouglasRel := by
  intro hm
  have h := hm 0 ![1, 0] le_rfl (fun i => by fin_cases i <;> simp) (fun he => by
    have := congrFun he 0
    simp at this)
  exact h.2 (by simp [cobbDouglasRel, prefOf])

/-- The hypotheses of MWG 3.C.1 hold for Cobb–Douglas although strong
monotonicity fails. -/
theorem cobbDouglas_hypotheses :
    Rational cobbDouglasRel ∧ MonotonePref cobbDouglasRel ∧ ContinuousPref cobbDouglasRel ∧
      ¬ StronglyMonotone cobbDouglasRel :=
  ⟨(represents_prefOf _).rational, monotonePref_cobbDouglas,
    continuousPref_prefOf (by fun_prop), not_stronglyMonotone_cobbDouglas⟩

/-- **Witness**: the canonical utility of Cobb–Douglas is `√(x₀ x₁)`. -/
theorem diagUtility_cobbDouglas {x : Fin 2 → ℝ} (hx : 0 ≤ x) :
    diagUtility cobbDouglasRel x = Real.sqrt (x 0 * x 1) := by
  obtain ⟨hr, hm, hc, -⟩ := cobbDouglas_hypotheses
  obtain ⟨h0, h1, h2⟩ := diagUtility_spec hr hm hc hx
  generalize diagUtility cobbDouglasRel x = u at h0 h1 h2 ⊢
  simp only [cobbDouglasRel, prefOf, diag] at h1 h2
  have heq : x 0 * x 1 = u * u := le_antisymm h1 h2
  rw [heq, Real.sqrt_mul_self h0]

end Econ
