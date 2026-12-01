/-
# Equilibrium without transitive or complete preferences (Mas-Colell 1974)

A special case of Mas-Colell (1974) and Gale–Mas-Colell (1975), for pure
exchange, proved by the Shafer–Sonnenschein (1975) method.

Mas-Colell (1974) and Gale–Mas-Colell (1975) prove that a competitive
equilibrium exists in an exchange economy whose consumers' strict preferences
need not be transitive or complete. Each consumer `a` has a strict preference
`P a` (`P a y x`: `y` is strictly better than `x`) with

* an open graph `{(x, y) | P a y x}` (continuity);
* convex upper sections `{y | P a y x}`;
* irreflexivity `¬ P a x x`;
* monotonicity: `x ≥ 0`, `y ≫ x` imply `P a y x`.

## Main results

* `exists_equilibrium_openGraph`: with strictly positive endowments there are
  prices `p` in the simplex and bundles `x a` in the budget sets with no strictly
  better affordable bundle, budgets exhausted, `∑ x ≤ ∑ e`, and
  `pᵢ (∑ eᵢ - ∑ xᵢ) = 0` (free disposal: goods in excess supply are free).
* `exists_equilibrium_openGraph_weighted`: the same with consumer `a` standing for
  a group of mass `mₐ > 0` and weighted market clearing `∑ mₐ xₐ ≤ ∑ mₐ eₐ`
  (used for continuum economies with finitely many types, `OpenGraphContinuum`).
* Witness (`cycP`): a "local" preference `y ≻ x ⟺ v(x)·y > v(x)·x` (compare
  with the tangent half-space at `x`); it has a strict-preference cycle
  (`cycP_cycle`), so no order-preserving utility exists (`cycP_no_utility`), yet
  an equilibrium exists (`cycP_exists_equilibrium`).

## Proof

Shafer–Sonnenschein (1975): `U_a(x, y) = min 1 (dist ((x, y), graphᶜ))` is
continuous and positive exactly when `y ≻_a x`. On a large box, the
correspondence sending `(p, x)` to (the prices maximizing `p · (∑ x - ∑ e)`) ×
(the convex hulls of the maximizers of `U_a(x_a, ·)` on the truncated budget
sets) satisfies Kakutani's hypotheses; budget sets are continuous because wealth
is positive. At a fixed point no consumer has a better truncated-affordable
bundle (else the convex hull of strictly better points would contain `x_a`).
Budgets bind by monotonicity, so excess supply is priced at zero, and a
convexity argument removes the truncation.

## Scope

Finitely many consumers, pure exchange; endowments strictly positive
(`e a ≫ 0`), which gives every consumer positive wealth at every price in the
simplex (Gale–Mas-Colell use weaker survival conditions and allow production).
The graph is assumed open, and the upper sections convex, on all of
`ℝ^ι × ℝ^ι`, not only on the orthant; a preference given only on the orthant
must be extended. Convex upper sections are stronger than Gale–Mas-Colell's
`x ∉ conv P(x)`. Under strong monotonicity one would also get `p ≫ 0` and exact
clearing; that corollary is not stated here.
-/
module

public import EconLean.GE.ExistenceGeneral
public import EconLean.Foundations.ConvexifiedCorrespondence

@[expose] public section

noncomputable section

namespace Econ

namespace OpenGraph

open Set Filter Topology Metric

variable {ι : Type*} [Fintype ι]

theorem continuous_cost_pair : Continuous fun z : (ι → ℝ) × (ι → ℝ) => cost z.1 z.2 :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

theorem continuous_cost_of {X : Type*} [TopologicalSpace X] {f g : X → ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => cost (f t) (g t) :=
  continuous_cost_pair.comp (hf.prodMk hg)

theorem cost_const (p : ι → ℝ) (c : ℝ) : cost p (fun _ => c) = (∑ i, p i) * c := by
  simp [cost, Finset.sum_mul]

/-! ### The Shafer–Sonnenschein utility -/

/-- The graph `{(x, y) | y ≻ x}` of a strict preference. -/
def prefGraph (Pa : (ι → ℝ) → (ι → ℝ) → Prop) : Set ((ι → ℝ) × (ι → ℝ)) := {z | Pa z.2 z.1}

/-- **Shafer–Sonnenschein utility**: `min 1` of the distance of `(x, y)` to the
complement of the graph. -/
def ssU (Pa : (ι → ℝ) → (ι → ℝ) → Prop) (x y : ι → ℝ) : ℝ :=
  min 1 (infDist (x, y) (prefGraph Pa)ᶜ)

variable {Pa : (ι → ℝ) → (ι → ℝ) → Prop}

theorem continuous_ssU (Pa : (ι → ℝ) → (ι → ℝ) → Prop) :
    Continuous fun z : (ι → ℝ) × (ι → ℝ) => ssU Pa z.1 z.2 :=
  continuous_const.min (continuous_infDist_pt _)

theorem continuous_ssU_of {X : Type*} [TopologicalSpace X] {f g : X → ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => ssU Pa (f t) (g t) := by
  unfold ssU
  exact continuous_const.min ((continuous_infDist_pt _).comp (hf.prodMk hg))

theorem ssU_le_one {x y : ι → ℝ} : ssU Pa x y ≤ 1 := min_le_left _ _

theorem ssU_pos_iff (hopen : IsOpen (prefGraph Pa)) {x y : ι → ℝ} (hirr : ¬ Pa x x) :
    0 < ssU Pa x y ↔ Pa y x := by
  have hne : ((prefGraph Pa)ᶜ).Nonempty := ⟨(x, x), hirr⟩
  rw [ssU, lt_min_iff, ← infDist_pos_iff_notMem_closure hne, hopen.isClosed_compl.closure_eq]
  simp [prefGraph]

/-! ### Truncated budget sets and best responses -/

/-- The box `[0, M]^ι`. -/
def box (M : ℝ) : Set (ι → ℝ) := Icc 0 (fun _ => M)

/-- The truncated budget set. -/
def bud (M : ℝ) (p : ι → ℝ) (w : ℝ) : Set (ι → ℝ) := {y | y ∈ box M ∧ cost p y ≤ w}

theorem isLinearMap_cost (p : ι → ℝ) : IsLinearMap ℝ (cost p) :=
  ⟨cost_add_right p, fun r y => cost_smul_right r p y⟩

theorem convex_costLe (p : ι → ℝ) (w : ℝ) : Convex ℝ {y : ι → ℝ | cost p y ≤ w} :=
  convex_halfSpace_le (isLinearMap_cost p) w

theorem convex_costGt (p : ι → ℝ) (w : ℝ) : Convex ℝ {y : ι → ℝ | w < cost p y} :=
  convex_halfSpace_gt (isLinearMap_cost p) w

theorem isCompact_bud (M : ℝ) (p : ι → ℝ) (w : ℝ) : IsCompact (bud M p w) :=
  isCompact_Icc.inter_right (isClosed_le (continuous_cost_of continuous_const continuous_id)
    continuous_const)

theorem convex_bud (M : ℝ) (p : ι → ℝ) (w : ℝ) : Convex ℝ (bud M p w) :=
  (convex_Icc _ _).inter (convex_costLe p w)

theorem zero_mem_bud {M : ℝ} (hM : 0 ≤ M) (p : ι → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (0 : ι → ℝ) ∈ bud M p w :=
  ⟨⟨le_rfl, fun _ => hM⟩, by simp [cost, hw]⟩

/-- The best value of `U(x, ·)` on the truncated budget set. -/
def val (Pa : (ι → ℝ) → (ι → ℝ) → Prop) (M : ℝ) (p : ι → ℝ) (w : ℝ) (x : ι → ℝ) : ℝ :=
  sSup (ssU Pa x '' bud M p w)

/-- The maximizers of `U(x, ·)` on the truncated budget set. -/
def best (Pa : (ι → ℝ) → (ι → ℝ) → Prop) (M : ℝ) (p : ι → ℝ) (w : ℝ) (x : ι → ℝ) :
    Set (ι → ℝ) :=
  {y | y ∈ bud M p w ∧ val Pa M p w x ≤ ssU Pa x y}

theorem le_val {M : ℝ} {p : ι → ℝ} {w : ℝ} {x y : ι → ℝ} (hy : y ∈ bud M p w) :
    ssU Pa x y ≤ val Pa M p w x :=
  le_csSup ⟨1, by rintro _ ⟨z, -, rfl⟩; exact ssU_le_one⟩ ⟨y, hy, rfl⟩

theorem best_subset_bud {M : ℝ} {p : ι → ℝ} {w : ℝ} {x : ι → ℝ} :
    best Pa M p w x ⊆ bud M p w := fun _ hy => hy.1

theorem best_nonempty {M : ℝ} (hM : 0 ≤ M) (p : ι → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ι → ℝ) :
    (best Pa M p w x).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_bud M p w).exists_isMaxOn ⟨0, zero_mem_bud hM p hw⟩
    (continuous_ssU_of continuous_const continuous_id).continuousOn
  refine ⟨y, hy, csSup_le ⟨_, ⟨y, hy, rfl⟩⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact isMaxOn_iff.1 hmax z hz

/-- **The best value is lower semicontinuous** when wealth is positive: a better
point can be made strictly cheaper by scaling, and then stays affordable nearby. -/
theorem val_lsc {X : Type*} [TopologicalSpace X] {π : X → ι → ℝ} {ω : X → ℝ} {ξ : X → ι → ℝ}
    (hπ : Continuous π) (hω : Continuous ω) (hξ : Continuous ξ) {M : ℝ} (hM : 0 ≤ M)
    {v : X} (hv : 0 < ω v) {c : ℝ} (hc : c < val Pa M (π v) (ω v) (ξ v)) :
    ∀ᶠ v' in 𝓝 v, c < val Pa M (π v') (ω v') (ξ v') := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ :=
    exists_lt_of_lt_csSup ((Set.Nonempty.image _ ⟨0, zero_mem_bud hM (π v) hv.le⟩)) hc
  have hcont : Continuous fun t : ℝ => ssU Pa (ξ v) (t • y) :=
    continuous_ssU_of continuous_const (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => ssU Pa (ξ v) (t • y)) (𝓝[<] (1 : ℝ))
      (𝓝 (ssU Pa (ξ v) y)) := by
    have h1 : ssU Pa (ξ v) ((1 : ℝ) • y) = ssU Pa (ξ v) y := by rw [one_smul]
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [h1] at this
  obtain ⟨t, htc, htI⟩ := ((ht.eventually (lt_mem_nhds hcy)).and (Ioo_mem_nhdsLT one_pos)).exists
  have hbox : t • y ∈ box M :=
    ⟨smul_nonneg htI.1.le hy.1.1, (smul_le_of_le_one_left hy.1.1 htI.2.le).trans hy.1.2⟩
  have hcost : cost (π v) (t • y) < ω v := by
    rw [cost_smul_right]
    nlinarith [hy.2, htI.1, htI.2]
  have h1 : ∀ᶠ v' in 𝓝 v, cost (π v') (t • y) < ω v' :=
    (isOpen_lt (continuous_cost_of hπ continuous_const) hω).mem_nhds hcost
  have h2 : ∀ᶠ v' in 𝓝 v, c < ssU Pa (ξ v') (t • y) :=
    ((continuous_ssU_of hξ continuous_const).tendsto v).eventually
      (lt_mem_nhds htc)
  filter_upwards [h1, h2] with v' h1 h2 using h2.trans_le (le_val ⟨hbox, h1.le⟩)

/-- **Closed graph of the best response** over a closed set on which wealth is
positive. -/
theorem isClosed_graph_best {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    {π : X → ι → ℝ} {ω : X → ℝ} {ξ : X → ι → ℝ} (hπ : Continuous π) (hω : Continuous ω)
    (hξ : Continuous ξ) {M : ℝ} (hM : 0 ≤ M) (hpos : ∀ v ∈ s, 0 < ω v) :
    IsClosed {q : X × (ι → ℝ) | q.1 ∈ s ∧ q.2 ∈ best Pa M (π q.1) (ω q.1) (ξ q.1)} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  rw [mem_closure_iff_frequently] at hq
  have hC : IsClosed {q : X × (ι → ℝ) | q.1 ∈ s ∧ q.2 ∈ box M ∧ cost (π q.1) q.2 ≤ ω q.1} :=
    (hs.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_cost_of (hπ.comp continuous_fst) continuous_snd)
        (hω.comp continuous_fst)))
  obtain ⟨hqs, hqbox, hqcost⟩ := hC.mem_of_frequently_of_tendsto
    (hq.mono fun q' h => ⟨h.1, h.2.1.1, h.2.1.2⟩) tendsto_id
  refine ⟨hqs, ⟨hqbox, hqcost⟩, not_lt.1 fun hlt => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have h1 : ∀ᶠ q' in 𝓝 q, c < val Pa M (π q'.1) (ω q'.1) (ξ q'.1) :=
    val_lsc (hπ.comp continuous_fst) (hω.comp continuous_fst) (hξ.comp continuous_fst) hM
      (hpos _ hqs) hc2
  have h2 : ∀ᶠ q' in 𝓝 q, ssU Pa (ξ q'.1) q'.2 < c :=
    ((continuous_ssU_of (hξ.comp continuous_fst) continuous_snd).tendsto
      q).eventually (gt_mem_nhds hc1)
  obtain ⟨q', hq', h1', h2'⟩ := (hq.and_eventually (h1.and h2)).exists
  exact lt_irrefl c ((h1'.trans_le hq'.2.2).trans h2')

/-! ### The price player -/

/-- Prices in the simplex maximizing the value of excess demand `z`. -/
def priceBR (z : ι → ℝ) : Set (ι → ℝ) :=
  {q | q ∈ priceSimplex ι ∧ ∀ q' ∈ priceSimplex ι, cost q' z ≤ cost q z}

theorem priceBR_nonempty [Nonempty ι] (z : ι → ℝ) : (priceBR z).Nonempty := by
  obtain ⟨q, hq, hmax⟩ := (isCompact_priceSimplex (ι := ι)).exists_isMaxOn priceSimplex_nonempty
    (continuous_cost_of continuous_id continuous_const).continuousOn
  exact ⟨q, hq, fun q' hq' => isMaxOn_iff.1 hmax q' hq'⟩

theorem convex_priceBR (z : ι → ℝ) : Convex ℝ (priceBR z) := by
  intro q1 h1 q2 h2 a b ha hb hab
  refine ⟨convex_priceSimplex h1.1 h2.1 ha hb hab, fun q' hq' => ?_⟩
  rw [cost_add_left, cost_smul_left, cost_smul_left]
  have e1 := mul_le_mul_of_nonneg_left (h1.2 q' hq') ha
  have e2 := mul_le_mul_of_nonneg_left (h2.2 q' hq') hb
  have e3 : a * cost q' z + b * cost q' z = cost q' z := by rw [← add_mul, hab, one_mul]
  linarith

theorem isClosed_graph_priceBR {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s)
    {ζ : X → ι → ℝ} (hζ : Continuous ζ) :
    IsClosed {r : X × (ι → ℝ) | r.1 ∈ s ∧ r.2 ∈ priceBR (ζ r.1)} := by
  refine isClosed_of_closure_subset fun r hr => ?_
  rw [mem_closure_iff_frequently] at hr
  have hC : IsClosed {r : X × (ι → ℝ) | r.1 ∈ s ∧ r.2 ∈ priceSimplex ι} :=
    (hs.preimage continuous_fst).inter
      ((isCompact_priceSimplex (ι := ι)).isClosed.preimage continuous_snd)
  obtain ⟨h1, h2⟩ := hC.mem_of_frequently_of_tendsto (hr.mono fun r' h => ⟨h.1, h.2.1⟩)
    tendsto_id
  refine ⟨h1, h2, fun q' hq' => ?_⟩
  have hCq : IsClosed {r : X × (ι → ℝ) | cost q' (ζ r.1) ≤ cost r.2 (ζ r.1)} :=
    isClosed_le (continuous_cost_of continuous_const (hζ.comp continuous_fst))
      (continuous_cost_of continuous_snd (hζ.comp continuous_fst))
  exact hCq.mem_of_frequently_of_tendsto (hr.mono fun r' h => h.2.2 q' hq') tendsto_id

theorem cost_pos_of_mem_priceSimplex {p e : ι → ℝ} (hp : p ∈ priceSimplex ι)
    (he : ∀ i, 0 < e i) : 0 < cost p e := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra h
    push Not at h
    have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith [hp.2]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (he i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (he j)⟩

/-! ### The fixed point -/

variable {α : Type*} [Fintype α]

/-- Weighted excess demand `∑ mₐ xₐ - ∑ mₐ eₐ`. -/
def excess (m : α → ℝ) (e x : α → ι → ℝ) : ι → ℝ := ∑ a, m a • x a - ∑ a, m a • e a

omit [Fintype ι] in
theorem excess_apply (m : α → ℝ) (e x : α → ι → ℝ) (i : ι) :
    excess m e x i = ∑ a, m a * x a i - ∑ a, m a * e a i := by
  simp [excess, Finset.sum_apply]

/-- The strategy set: prices in the simplex, bundles in the box. -/
def sset (M : ℝ) : Set ((ι → ℝ) × (α → ι → ℝ)) :=
  priceSimplex ι ×ˢ Set.pi univ fun _ => box M

/-- The Shafer–Sonnenschein correspondence. -/
def corr (P : α → (ι → ℝ) → (ι → ℝ) → Prop) (m : α → ℝ) (e : α → ι → ℝ) (M : ℝ)
    (v : (ι → ℝ) × (α → ι → ℝ)) : Set ((ι → ℝ) × (α → ι → ℝ)) :=
  priceBR (excess m e v.2) ×ˢ
    Set.pi univ fun a => convexHull ℝ (best (P a) M v.1 (cost v.1 (e a)) (v.2 a))

theorem exists_fixedPoint_corr [Nonempty ι] (P : α → (ι → ℝ) → (ι → ℝ) → Prop) (m : α → ℝ)
    (e : α → ι → ℝ) (he : ∀ a i, 0 < e a i) {M : ℝ} (hM : 0 ≤ M) :
    ∃ v ∈ sset (α := α) M, v ∈ corr P m e M v := by
  have hcl : IsClosed (sset (ι := ι) (α := α) M) :=
    (isCompact_priceSimplex.prod (isCompact_univ_pi fun _ => isCompact_Icc)).isClosed
  have hwpos : ∀ a, ∀ v ∈ sset (ι := ι) (α := α) M, 0 < cost v.1 (e a) :=
    fun a v hv => cost_pos_of_mem_priceSimplex hv.1 (he a)
  have hsconv : Convex ℝ (sset (ι := ι) (α := α) M) :=
    convex_priceSimplex.prod (convex_pi fun _ _ => convex_Icc _ _)
  have hscomp : IsCompact (sset (ι := ι) (α := α) M) :=
    isCompact_priceSimplex.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsne : (sset (ι := ι) (α := α) M).Nonempty :=
    ⟨(priceSimplex_nonempty.some, fun _ => 0), priceSimplex_nonempty.some_mem,
      fun _ _ => ⟨le_rfl, fun _ => hM⟩⟩
  refine kakutani_fixedPoint hsconv hscomp hsne ?_ ?_ ?_ ?_
  · rintro v hv w ⟨hw1, hw2⟩
    exact ⟨hw1.1, fun a _ =>
      (convexHull_min best_subset_bud (convex_bud M _ _) (hw2 a (mem_univ a))).1⟩
  · intro v hv
    exact (priceBR_nonempty _).prod (univ_pi_nonempty_iff.2 fun a =>
      (best_nonempty hM _ (hwpos a v hv).le _).convexHull)
  · intro v _
    exact (convex_priceBR _).prod (convex_pi fun a _ => convex_convexHull ℝ _)
  · have hA : IsClosed {w : ((ι → ℝ) × (α → ι → ℝ)) × ((ι → ℝ) × (α → ι → ℝ)) |
        w.1 ∈ sset M ∧ w.2.1 ∈ priceBR (excess m e w.1.2)} := by
      have h := isClosed_graph_priceBR hcl (ζ := fun v : (ι → ℝ) × (α → ι → ℝ) => excess m e v.2)
        (by unfold excess; fun_prop)
      exact h.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hB : ∀ a, IsClosed {w : ((ι → ℝ) × (α → ι → ℝ)) × ((ι → ℝ) × (α → ι → ℝ)) |
        w.1 ∈ sset M ∧ w.2.2 a ∈ convexHull ℝ (best (P a) M w.1.1 (cost w.1.1 (e a)) (w.1.2 a))} := by
      intro a
      have hg := isClosed_graph_best (Pa := P a) hcl continuous_fst
        (continuous_cost_of continuous_fst continuous_const)
        ((continuous_apply a).comp continuous_snd) hM (hwpos a)
      have hconv := isClosed_graph_convexHull_on (isCompact_Icc (a := (0 : ι → ℝ))
        (b := fun _ => M)) (Φ := fun v : (ι → ℝ) × (α → ι → ℝ) =>
          best (P a) M v.1 (cost v.1 (e a)) (v.2 a)) (fun v _ y hy => hy.1.1) hg
      have hf : Continuous fun w : ((ι → ℝ) × (α → ι → ℝ)) × ((ι → ℝ) × (α → ι → ℝ)) =>
          (w.1, w.2.2 a) := by fun_prop
      exact hconv.preimage hf
    have heq : {w : ((ι → ℝ) × (α → ι → ℝ)) × ((ι → ℝ) × (α → ι → ℝ)) |
        w.1 ∈ sset M ∧ w.2 ∈ corr P m e M w.1} =
        {w | w.1 ∈ sset M ∧ w.2.1 ∈ priceBR (excess m e w.1.2)} ∩
          ⋂ a, {w | w.1 ∈ sset M ∧
            w.2.2 a ∈ convexHull ℝ (best (P a) M w.1.1 (cost w.1.1 (e a)) (w.1.2 a))} := by
      ext w
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, mem_iInter.2 fun a => ⟨h1, h3 a (mem_univ a)⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun a _ => (mem_iInter.1 h3 a).2⟩
    rw [heq]
    exact hA.inter (isClosed_iInter hB)

/-! ### Main theorem -/

/-- **Weighted version**: consumer `a` stands for a group of mass `mₐ > 0` of
identical consumers (all choosing `x a`); market clearing is weighted. -/
theorem exists_equilibrium_openGraph_weighted [Nonempty ι] [DecidableEq ι]
    (P : α → (ι → ℝ) → (ι → ℝ) → Prop) (m : α → ℝ) (hm : ∀ a, 0 < m a) (e : α → ι → ℝ)
    (he : ∀ a i, 0 < e a i)
    (hopen : ∀ a, IsOpen {z : (ι → ℝ) × (ι → ℝ) | P a z.2 z.1})
    (hconv : ∀ a x, Convex ℝ {y | P a y x}) (hirr : ∀ a x, ¬ P a x x)
    (hmono : ∀ a x y, 0 ≤ x → (∀ i, x i < y i) → P a y x) :
    ∃ p ∈ priceSimplex ι, ∃ x : α → ι → ℝ,
      (∀ a, x a ∈ budgetSet p (cost p (e a)) ∧
        ∀ y ∈ budgetSet p (cost p (e a)), ¬ P a y (x a)) ∧
      (∀ a, cost p (x a) = cost p (e a)) ∧
      (∀ i, ∑ a, m a * x a i ≤ ∑ a, m a * e a i) ∧
      ∀ i, p i * (∑ a, m a * e a i - ∑ a, m a * x a i) = 0 := by
  set S : ℝ := ∑ b, m b * ∑ i, e b i with hSdef
  set M : ℝ := ∑ a, S / m a + 1 with hMdef
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hm b).le (Finset.sum_nonneg fun i _ => (he b i).le)
  have hM : 0 ≤ M := by
    have : 0 ≤ ∑ a, S / m a := Finset.sum_nonneg fun a _ => div_nonneg hS0 (hm a).le
    linarith
  have hM1 : ∀ a i, (∑ b, m b * e b i) / m a ≤ M - 1 := fun a i => by
    rw [hMdef, add_sub_cancel_right]
    have h1 : ∑ b, m b * e b i ≤ S := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => e b j)
        (fun j _ => (he b j).le) (Finset.mem_univ i)) (hm b).le
    exact (div_le_div_of_nonneg_right h1 (hm a).le).trans (Finset.single_le_sum
      (f := fun a => S / m a) (fun a _ => div_nonneg hS0 (hm a).le) (Finset.mem_univ a))
  obtain ⟨⟨p, x⟩, ⟨hp, -⟩, hpBR, hxbest⟩ := exists_fixedPoint_corr P m e he hM
  simp only at hpBR hxbest
  have hp0 : ∀ i, 0 ≤ p i := fun i => hp.1 i
  have hw : ∀ a, 0 < cost p (e a) := fun a => cost_pos_of_mem_priceSimplex hp (he a)
  -- no strictly better point in the truncated budget set
  have hA : ∀ a, ∀ y ∈ bud M p (cost p (e a)), ¬ P a y (x a) := by
    intro a y hy hP
    have hiff := fun y' => ssU_pos_iff (Pa := P a) (hopen a) (x := x a) (y := y') (hirr a (x a))
    have hUpos : 0 < ssU (P a) (x a) y := (hiff y).2 hP
    have hsub : best (P a) M p (cost p (e a)) (x a) ⊆ {y | P a y (x a)} := fun y' hy' =>
      (hiff y').1 (hUpos.trans_le ((le_val hy).trans hy'.2))
    exact hirr a (x a) (convexHull_min hsub (hconv a (x a)) (hxbest a (mem_univ a)))
  have hB : ∀ a, x a ∈ bud M p (cost p (e a)) := fun a =>
    convexHull_min best_subset_bud (convex_bud M p _) (hxbest a (mem_univ a))
  have hx0 : ∀ a i, 0 ≤ x a i := fun a i => (hB a).1.1 i
  -- excess demand is nonpositive
  have hz : ∀ i, ∑ a, m a * x a i ≤ ∑ a, m a * e a i := by
    have hsum : cost p (excess m e x) ≤ 0 := by
      rw [excess, cost_sub_right, cost_sum, cost_sum]
      simp only [cost_smul_right]
      linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hB a).2 (hm a).le]
    intro i
    have hsing : (Pi.single i 1 : ι → ℝ) ∈ priceSimplex ι :=
      ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
    have h := (hpBR.2 _ hsing).trans hsum
    have hc : cost (Pi.single i 1) (excess m e x) = excess m e x i := by
      simp [cost, Pi.single_apply]
    rw [hc, excess_apply] at h
    linarith
  have hxM : ∀ a i, x a i ≤ M - 1 := fun a i => by
    have h1 : m a * x a i ≤ ∑ b, m b * x b i :=
      Finset.single_le_sum (f := fun b => m b * x b i)
        (fun b _ => mul_nonneg (hm b).le (hx0 b i)) (Finset.mem_univ a)
    have h2 : x a i ≤ (∑ b, m b * e b i) / m a := by
      rw [le_div_iff₀ (hm a)]; linarith [hz i]
    linarith [hM1 a i]
  -- budgets bind (monotonicity)
  have hC : ∀ a, cost p (x a) = cost p (e a) := by
    intro a
    refine le_antisymm (hB a).2 (not_lt.1 fun hlt => ?_)
    set ε : ℝ := min (1 / 2) (cost p (e a) - cost p (x a)) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ cost p (e a) - cost p (x a) := min_le_right _ _
    refine hA a (x a + fun _ => ε) ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      (hmono a _ _ (fun i => hx0 a i) fun i => ?_)
    · show (0 : ℝ) ≤ x a i + ε
      linarith [hx0 a i]
    · show x a i + ε ≤ M
      linarith [hxM a i]
    · rw [cost_add_right, cost_const, hp.2, one_mul]
      linarith
    · show x a i < x a i + ε
      linarith
  have hslack : ∀ i, p i * (∑ a, m a * e a i - ∑ a, m a * x a i) = 0 := by
    have hpz : cost p (excess m e x) = 0 := by
      rw [excess, cost_sub_right, cost_sum, cost_sum]
      simp [cost_smul_right, hC]
    have hterm : ∀ i ∈ Finset.univ, p i * excess m e x i ≤ 0 := fun i _ => by
      rw [excess_apply]; nlinarith [hp0 i, hz i]
    have := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hpz
    intro i
    have h := this i (Finset.mem_univ i)
    rw [excess_apply] at h
    linarith
  refine ⟨p, hp, x, fun a => ⟨⟨fun i => hx0 a i, (hB a).2⟩, fun y hy hP => ?_⟩, hC, hz, hslack⟩
  -- remove the truncation: mix a slightly scaled-down `y` with `x a + ε𝟙`
  have hW := hw a
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), P a (t • y) (x a) := by
    have hcont : Continuous fun t : ℝ => (x a, t • y) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    have h1 : (x a, (1 : ℝ) • y) ∈ {z : (ι → ℝ) × (ι → ℝ) | P a z.2 z.1} := by
      simpa using hP
    exact ((hcont.tendsto 1).eventually ((hopen a).mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hPt, htI⟩ := (hev.and (Ioo_mem_nhdsLT one_pos)).exists
  set y1 : ι → ℝ := t • y with hy1
  have hy10 : ∀ i, 0 ≤ y1 i := fun i => mul_nonneg htI.1.le (hy.1 i)
  have hcy1 : cost p y1 < cost p (e a) := by
    rw [hy1, cost_smul_right]; nlinarith [hy.2, htI.1, htI.2]
  set δ : ℝ := cost p (e a) - cost p y1 with hδdef
  have hδ : 0 < δ := by linarith
  set Y : ℝ := ∑ i, y1 i with hYdef
  have hY : ∀ i, y1 i ≤ Y := fun i =>
    Finset.single_le_sum (f := y1) (fun j _ => hy10 j) (Finset.mem_univ i)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun j _ => hy10 j
  set s : ℝ := 1 / (4 * (Y + δ + 1)) with hsdef
  have hpos4 : 0 < 4 * (Y + δ + 1) := by linarith
  have hs0 : 0 < s := by positivity
  have hs4 : s * (4 * (Y + δ + 1)) = 1 := by rw [hsdef]; field_simp
  have hs1 : s < 1 := by nlinarith
  have hsYd : s * (Y + δ) ≤ 1 / 4 := by nlinarith
  set ε : ℝ := s * δ with hεdef
  have hε0 : 0 < ε := mul_pos hs0 hδ
  have hxe : P a (x a + fun _ => ε) (x a) :=
    hmono a _ _ (fun i => hx0 a i) fun i => by show x a i < x a i + ε; linarith
  have hzP : P a ((1 - s) • (x a + fun _ => ε) + s • y1) (x a) :=
    hconv a (x a) hxe hPt (by linarith) hs0.le (by ring)
  refine hA a _ ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩ hzP
  · show (0 : ℝ) ≤ (1 - s) * (x a i + ε) + s * y1 i
    have := hx0 a i
    have := hy10 i
    nlinarith
  · show (1 - s) * (x a i + ε) + s * y1 i ≤ M
    have h1 : (1 - s) * (x a i + ε) ≤ x a i + ε := by nlinarith [hx0 a i]
    have h2 : s * y1 i ≤ s * Y := mul_le_mul_of_nonneg_left (hY i) hs0.le
    have h3 : ε + s * Y ≤ 1 / 4 := by rw [hεdef]; nlinarith
    linarith [hxM a i]
  · rw [cost_add_right, cost_smul_right, cost_smul_right, cost_add_right, hC a, cost_const, hp.2,
      one_mul]
    have : (1 - s) * (cost p (e a) + ε) + s * cost p y1 = cost p (e a) - s ^ 2 * δ := by
      rw [hεdef, hδdef]; ring
    rw [this]
    nlinarith [sq_nonneg s]

/-- **Equilibrium without transitive or complete preferences** (a special case
of Mas-Colell 1974 and Gale–Mas-Colell 1975). In an exchange economy with finitely many consumers,
let each strict preference `P a` have an open graph, convex upper sections, be
irreflexive and monotone (`x ≥ 0`, `y ≫ x ⇒ y ≻ x`), and let every endowment be
strictly positive. Then there are prices `p` in the simplex and bundles `x a`
such that each `x a` is affordable with no strictly better affordable bundle
and exhausts the budget, `∑ x ≤ ∑ e`, and every good in excess supply has price
zero. -/
theorem exists_equilibrium_openGraph [Nonempty ι] [DecidableEq ι]
    (P : α → (ι → ℝ) → (ι → ℝ) → Prop) (e : α → ι → ℝ) (he : ∀ a i, 0 < e a i)
    (hopen : ∀ a, IsOpen {z : (ι → ℝ) × (ι → ℝ) | P a z.2 z.1})
    (hconv : ∀ a x, Convex ℝ {y | P a y x}) (hirr : ∀ a x, ¬ P a x x)
    (hmono : ∀ a x y, 0 ≤ x → (∀ i, x i < y i) → P a y x) :
    ∃ p ∈ priceSimplex ι, ∃ x : α → ι → ℝ,
      (∀ a, x a ∈ budgetSet p (cost p (e a)) ∧
        ∀ y ∈ budgetSet p (cost p (e a)), ¬ P a y (x a)) ∧
      (∀ a, cost p (x a) = cost p (e a)) ∧
      (∀ i, ∑ a, x a i ≤ ∑ a, e a i) ∧ ∀ i, p i * (∑ a, e a i - ∑ a, x a i) = 0 := by
  obtain ⟨p, hp, x, h1, h2, h3, h4⟩ := exists_equilibrium_openGraph_weighted P (fun _ => 1)
    (fun _ => one_pos) e he hopen hconv hirr hmono
  exact ⟨p, hp, x, h1, h2, fun i => by simpa using h3 i, fun i => by simpa using h4 i⟩

/-! ### Witness: cyclic preferences -/

/-- The direction field `v(x) = (1, 1/2 + x₀²/4)`. -/
def cycV (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 1 / 2 + x 0 ^ 2 / 4]

/-- **A cyclic strict preference**: `y ≻ x ⟺ v(x)·x < v(x)·y`. Each upper section
is an open half-space (the tangent half-space at `x`); comparisons against
tangent half-spaces need not be transitive, and here `≻` cycles. -/
def cycP (y x : Fin 2 → ℝ) : Prop := cost (cycV x) x < cost (cycV x) y

theorem cycP_iff {x y : Fin 2 → ℝ} :
    cycP y x ↔ x 0 + (1 / 2 + x 0 ^ 2 / 4) * x 1 < y 0 + (1 / 2 + x 0 ^ 2 / 4) * y 1 := by
  simp [cycP, cost, cycV, Fin.sum_univ_two]

theorem isOpen_cycP : IsOpen {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cycP z.2 z.1} := by
  have : {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | cycP z.2 z.1} = {z | z.1 0 + (1 / 2 + z.1 0 ^ 2 / 4) *
      z.1 1 < z.2 0 + (1 / 2 + z.1 0 ^ 2 / 4) * z.2 1} := by
    ext z; exact cycP_iff
  rw [this]
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem convex_cycP (x : Fin 2 → ℝ) : Convex ℝ {y | cycP y x} := by
  intro y1 h1 y2 h2 a b ha hb hab
  exact convex_costGt (cycV x) (cost (cycV x) x) h1 h2 ha hb hab

theorem irrefl_cycP (x : Fin 2 → ℝ) : ¬ cycP x x := lt_irrefl _

theorem mono_cycP (x y : Fin 2 → ℝ) (_ : 0 ≤ x) (h : ∀ i, x i < y i) : cycP y x := by
  rw [cycP_iff]
  have hk : 0 < 1 / 2 + x 0 ^ 2 / 4 := by positivity
  nlinarith [h 0, h 1]

/-- **The preference cycles**: `(1,1) ≻ (0,2)`, `(2,0) ≻ (1,1)`, `(0,2) ≻ (2,0)`. -/
theorem cycP_cycle : cycP ![1, 1] ![0, 2] ∧ cycP ![2, 0] ![1, 1] ∧ cycP ![0, 2] ![2, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [cycP_iff] <;> norm_num

/-- Hence no utility, even one only required to be strictly increasing along
`≻`, exists: the preference is neither transitive nor representable. -/
theorem cycP_no_utility : ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ∀ x y, cycP y x → u x < u y := by
  rintro ⟨u, hu⟩
  obtain ⟨h1, h2, h3⟩ := cycP_cycle
  linarith [hu _ _ h1, hu _ _ h2, hu _ _ h3]

/-- **Witness**: two consumers with the cyclic preference, each owning `(1, 1)`:
an equilibrium exists. -/
theorem cycP_exists_equilibrium :
    ∃ p ∈ priceSimplex (Fin 2), ∃ x : Fin 2 → Fin 2 → ℝ,
      (∀ a, x a ∈ budgetSet p (cost p ![1, 1]) ∧
        ∀ y ∈ budgetSet p (cost p ![1, 1]), ¬ cycP y (x a)) ∧
      (∀ a, cost p (x a) = cost p ![1, 1]) ∧
      (∀ i, ∑ a, x a i ≤ ∑ _a : Fin 2, (![1, 1] : Fin 2 → ℝ) i) ∧
      ∀ i, p i * (∑ _a : Fin 2, (![1, 1] : Fin 2 → ℝ) i - ∑ a, x a i) = 0 :=
  exists_equilibrium_openGraph (α := Fin 2) (fun _ => cycP) (fun _ => ![1, 1])
    (fun _ i => by fin_cases i <;> norm_num) (fun _ => isOpen_cycP) (fun _ => convex_cycP)
    (fun _ => irrefl_cycP) (fun _ => mono_cycP)

end OpenGraph

end Econ
