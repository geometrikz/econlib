/-
# Equilibrium distributions with non-transitive preferences and infinitely many types

A large economy described by a **distribution of characteristics**
(Hildenbrand 1974) whose agents have strict preferences that need be neither
transitive nor complete (Mas-Colell 1974; in the spirit of the continuum
theory of Khan–Vohra 1984, but distributional and with convex preferences). Types `t` lie in a compact metric space `K`, distributed by an arbitrary
Borel probability measure `ν` (e.g. a continuum of pairwise distinct types).
Type `t` has a strict preference `Q t` whose graph `{(t, x, y) | y ≻_t x}` is
open jointly in the type and both bundles, with convex upper sections,
irreflexive and monotone (`x ≥ 0`, `y ≫ x ⇒ y ≻ x`), and an endowment
`ω t ≫ 0` continuous in `t`.

## Main results

* `sMax`, `isClosed_sMax_graph`: strict-budget maximality has a closed graph in
  (prices, type, bundle), for all prices.
* `not_pref_of_mem_sMax`, `cost_eq_of_mem_sMax`: at positive wealth and nonnegative prices it is full
  maximality over the budget set, and budgets bind under monotonicity.
* `exists_openGraphStage`: a cellwise approximation using the weighted
  finite-consumer theorem `exists_equilibrium_openGraph_weighted`.
* `exists_equilibriumDistribution_openGraph`: there are prices `p` in the simplex
  and a distribution `ρ` on types × bundles with type marginal `ν` such that
  `ρ`-a.e. `(t, x)` has `x` affordable for `t`, exhausting the budget, with no
  strictly better affordable bundle; `∫ x dρ ≤ ∫ ω dν` (integrable), and goods
  in excess supply are free.
* Witness `cycQ_exists_equilibriumDistribution`: a uniform continuum of pairwise
  distinct types `t ∈ [0, 1]` (`cycQ_injective`), each with a cyclic
  preference (`cycQ_cycle`, no utility: `cycQ_no_utility`) and endowment
  `(1 + t, 2 - t)`.

## Proof

The finite-economy step is Shafer–Sonnenschein 1975 / Gale–Mas-Colell 1975
(`exists_equilibrium_openGraph_weighted`). Partition `K` into cells of diameter `< 1/(k+1)` and solve the finite economy of
cell centres with cell masses as weights; give each type in a cell its centre's
bundle. Prices may approach the boundary of the simplex, so bundles are not
uniformly bounded, but mean bundles are (`≤ ∑ ω`), and Markov's inequality gives
tightness. Prokhorov plus compactness of the simplex give a convergent
subsequence. The marginal passes to the limit; the support condition passes by
the portmanteau theorem and the closed `sMax` graph; Fatou (by truncation) gives
`∫ x ≤ ∫ ω`; then Walras' law and complementary slackness.

## Scope

Distributional form only: realizing the distribution as an individual allocation
`a ↦ x a` on a nonatomic population is not done here. The hypotheses are
neither nested with nor weaker than Khan–Vohra's: we need more regularity in the
type (compact metric type space, preference graph jointly open in the type,
`ω t ≫ 0` for every type and continuous in it), whereas they allow measurable
dependence on the agent and only `∫ ω ≫ 0`; and we require convex upper
sections, whereas in a nonatomic continuum convexity is not needed (Lyapunov
convexifies; Aumann 1966, Khan–Vohra 1984). They obtain exact clearing under
stronger desirability. Free-disposal equilibrium (`∫ x ≤ ∫ ω`, excess-supply goods free) rather
than exact clearing, as for merely monotone preferences.
-/
module

public import EconLean.GE.OpenGraphContinuum
public import EconLean.GE.QuasiEquilibrium

@[expose] public section

noncomputable section

namespace Econ

namespace OpenGraph

open Filter Topology Set MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- **Strict-budget maximality**: affordable, nonnegative, and no strictly better
bundle `y ≥ 0` costs strictly less than the wealth. -/
def sMax (Q : (ι → ℝ) → (ι → ℝ) → Prop) (p : ι → ℝ) (w : ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ cost p x ≤ w ∧ ∀ y, 0 ≤ y → cost p y < w → ¬ Q y x}

/-- **The strict-budget maximality graph is closed** when the preference graph is
jointly open in the type. -/
theorem isClosed_sMax_graph {K : Type*} [TopologicalSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    {ω : K → ι → ℝ} (hω : Continuous ω) :
    IsClosed {z : (ι → ℝ) × K × (ι → ℝ) | z.2.2 ∈ sMax (Q z.2.1) z.1 (cost z.1 (ω z.2.1))} := by
  have hq : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.1 := continuous_fst
  have ht : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.2.1 :=
    continuous_fst.comp continuous_snd
  have hx : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.2.2 :=
    continuous_snd.comp continuous_snd
  have hw : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => cost z.1 (ω z.2.1) :=
    DistExistence.continuous_cost.comp (hq.prodMk (hω.comp ht))
  have : {z : (ι → ℝ) × K × (ι → ℝ) | z.2.2 ∈ sMax (Q z.2.1) z.1 (cost z.1 (ω z.2.1))} =
      {z | 0 ≤ z.2.2} ∩ {z | cost z.1 z.2.2 ≤ cost z.1 (ω z.2.1)} ∩
        (⋃ y : ι → ℝ, ⋃ (_ : 0 ≤ y), {z | cost z.1 y < cost z.1 (ω z.2.1)} ∩
          {z | Q z.2.1 y z.2.2})ᶜ := by
    ext z
    simp only [sMax, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists,
      not_and]
    exact and_assoc.symm
  rw [this]
  refine ((isClosed_le continuous_const hx).inter
    (isClosed_le (DistExistence.continuous_cost.comp (hq.prodMk hx)) hw)).inter
    (isOpen_iUnion fun y => isOpen_iUnion fun _ => ?_).isClosed_compl
  exact (isOpen_lt (DistExistence.continuous_cost.comp (hq.prodMk continuous_const)) hw).inter
    (hQ.preimage (ht.prodMk (hx.prodMk continuous_const)))

/-- At positive wealth and nonnegative prices, strict-budget maximality gives
maximality over the whole budget set (scale a better bundle down slightly). -/
theorem not_pref_of_mem_sMax {Q : (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : ∀ x, IsOpen {y | Q y x}) {p : ι → ℝ} (hp : 0 ≤ p) {w : ℝ} (hw : 0 < w)
    {x : ι → ℝ} (hx : x ∈ sMax Q p w) : ∀ y ∈ budgetSet p w, ¬ Q y x := by
  intro y hy hP
  have hcy0 : 0 ≤ cost p y := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hy.1 i)
  have hcont : Tendsto (fun s : ℝ => s • y) (𝓝 1) (𝓝 y) := by
    have : Continuous fun s : ℝ => s • y := continuous_id.smul continuous_const
    simpa using this.tendsto 1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually ((hQ x).mem_nhds hP))
  set s : ℝ := max (1 / 2) (1 - ε / 2) with hsdef
  have hs : s < 1 := max_lt (by norm_num) (by linarith)
  have hs1 : Q (s • y) x := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right (1 / 2 : ℝ) (1 - ε / 2); linarith
    · linarith)
  have hcs : cost p (s • y) = s * cost p y := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine hx.2.2 (s • y) (fun i => mul_nonneg (by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)])
    (hy.1 i)) ?_ hs1
  rw [hcs]
  rcases eq_or_lt_of_le hcy0 with h | h
  · rw [← h, mul_zero]; exact hw
  · calc s * cost p y < 1 * cost p y := mul_lt_mul_of_pos_right hs h
      _ = cost p y := one_mul _
      _ ≤ w := hy.2

/-- **Budgets bind** under monotonicity, for prices in the simplex. -/
theorem cost_eq_of_mem_sMax {Q : (ι → ℝ) → (ι → ℝ) → Prop}
    (hmono : ∀ x y, 0 ≤ x → (∀ i, x i < y i) → Q y x) {p : ι → ℝ}
    (hp : p ∈ priceSimplex ι) {w : ℝ} {x : ι → ℝ} (hx : x ∈ sMax Q p w) : cost p x = w := by
  refine le_antisymm hx.2.1 (not_lt.1 fun hlt => ?_)
  set δ : ℝ := (w - cost p x) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine hx.2.2 (x + fun _ => δ) (fun i => add_nonneg (hx.1 i) hδ0.le) ?_ (hmono x _ hx.1 fun i => by simp [hδ0])
  rw [cost_add_right, cost_const, hp.2, one_mul]
  linarith

/-- **One approximation stage.** Group the types into cells of diameter `< ε`,
solve the weighted finite economy of cell centres
(`exists_equilibrium_openGraph_weighted`), and give every type in a cell its
centre's bundle. The result is a distribution `ρ` with type marginal `ν` (hence a
probability measure), concentrated (in the outer sense: every measurable set
containing them has full measure) on pairs `(t, x)` with `x` strict-budget maximal for a type within
`ε` of `t`, whose mean bundle is at most the mean of a cellwise-constant
approximation `ω'` of the endowment map. -/
theorem exists_openGraphStage [Nonempty ι] [DecidableEq ι] {K : Type*} [MetricSpace K]
    [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {ω : K → ι → ℝ} (hωpos : ∀ t i, 0 < ω t i)
    (ν : Measure K) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ι → ℝ) (ρ : Measure (K × (ι → ℝ))) (ω' : K → ι → ℝ),
      p ∈ priceSimplex ι ∧ ρ.map Prod.fst = ν ∧
      (∀ F, MeasurableSet F → (∀ t t' x, dist t t' < ε →
        x ∈ sMax (Q t') p (cost p (ω t')) → (t, x) ∈ F) → ρ Fᶜ = 0) ∧
      Measurable ω' ∧ (∀ t, ∃ t', dist t t' < ε ∧ ω' t = ω t') ∧
      (∀ i, Integrable (fun z : K × (ι → ℝ) => z.2 i) ρ) ∧
      ∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, ω' t i ∂ν := by
  classical
  obtain ⟨N, c, τ, hτ, hτN, hτd⟩ := DistExistence.exists_cells (K := K) hε
  set A : ℕ → Set K := fun n => τ ⁻¹' {n} with hAdef
  have hA : ∀ n, MeasurableSet (A n) := fun n => hτ (measurableSet_singleton n)
  have hAdisj : PairwiseDisjoint (↑(Finset.range N) : Set ℕ) A := by
    intro a _ b _ hab
    exact Set.disjoint_left.2 fun t h1 h2 => hab (h1.symm.trans h2)
  have hpart : ∀ s, MeasurableSet s → ν s = ∑ n ∈ Finset.range N, ν (s ∩ A n) := by
    intro s hs
    have hU' : s = ⋃ n ∈ Finset.range N, s ∩ A n := by
      ext t
      simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop]
      exact ⟨fun h => ⟨τ t, hτN t, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    conv_lhs => rw [hU']
    exact measure_biUnion_finset (fun a ha b hb hab => (hAdisj ha hb hab).mono
      inter_subset_right inter_subset_right) fun n _ => hs.inter (hA n)
  set m : ℕ → ℝ := fun n => ν.real (A n) with hmdef
  have hm0 : ∀ n, 0 ≤ m n := fun n => measureReal_nonneg
  set S := (Finset.range N).filter fun n => 0 < m n with hSdef
  have hmS : ∀ n : S, 0 < m n.1 := fun n => (Finset.mem_filter.1 n.2).2
  have hzero : ∀ n, n ∈ Finset.range N → n ∉ S → ν (A n) = 0 := fun n hn hnS => by
    have : ¬ 0 < m n := fun h => hnS (Finset.mem_filter.2 ⟨hn, h⟩)
    have h0 : m n = 0 := le_antisymm (not_lt.1 this) (hm0 n)
    rwa [hmdef, measureReal_eq_zero_iff] at h0
  -- the weighted finite economy of cell centres
  obtain ⟨p, hpΔ, x, hxmax, -, hclear, -⟩ := exists_equilibrium_openGraph_weighted
    (α := S) (fun n => Q (c n.1)) (fun n => m n.1) hmS (fun n => ω (c n.1))
    (fun n => hωpos (c n.1))
    (fun n => hQ.preimage (continuous_const.prodMk continuous_id))
    (fun n => hconv (c n.1)) (fun n => hirr (c n.1)) (fun n => hmono (c n.1))
  have hxs : ∀ n : S, x n ∈ sMax (Q (c n.1)) p (cost p (ω (c n.1))) := fun n =>
    ⟨(hxmax n).1.1, (hxmax n).1.2, fun y hy hlt => (hxmax n).2 y ⟨hy, hlt.le⟩⟩
  -- the distribution on types × bundles
  set g : S → K → K × (ι → ℝ) := fun n t => (t, x n) with hgdef
  have hg : ∀ n, Measurable (g n) := fun n => measurable_id.prodMk measurable_const
  set ρ : Measure (K × (ι → ℝ)) := ∑ n : S, (ν.restrict (A n.1)).map (g n) with hρdef
  have hρapply : ∀ F, MeasurableSet F → ρ F = ∑ n : S, ν (g n ⁻¹' F ∩ A n.1) := by
    intro F hF
    simp only [hρdef, FunLike.coe_sum, Finset.sum_apply,
      Measure.map_apply (hg _) hF, Measure.restrict_apply (hg _ hF)]
  refine ⟨p, ρ, fun t => ω (c (τ t)), hpΔ, ?_, ?_, ?_, fun t => ⟨c (τ t), hτd t, rfl⟩, ?_, ?_⟩
  · -- type marginal
    ext F hF
    rw [Measure.map_apply measurable_fst hF, hρapply _ (measurable_fst hF)]
    have hpre : ∀ n, g n ⁻¹' (Prod.fst ⁻¹' F) = F := fun n => rfl
    simp only [hpre]
    rw [hpart F hF, Finset.sum_coe_sort S (fun n => ν (F ∩ A n))]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnS => ?_
    exact measure_mono_null inter_subset_right (hzero n hn hnS)
  · -- concentration
    intro F hF hFsub
    rw [hρapply _ hF.compl]
    refine Finset.sum_eq_zero fun n _ => ?_
    have : g n ⁻¹' Fᶜ ∩ A n.1 = ∅ := by
      ext t
      simp only [mem_inter_iff, Set.mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hnot ht
      have hτt : τ t = n.1 := ht
      exact hnot (hFsub t (c n.1) (x n) (by rw [← hτt]; exact hτd t) (hxs n))
    rw [this, measure_empty]
  · exact (measurable_from_nat (f := fun n => ω (c n))).comp hτ
  · intro i
    have hfc : Continuous fun z : K × (ι → ℝ) => z.2 i := (continuous_apply i).comp continuous_snd
    rw [hρdef, integrable_finsetSum_measure]
    intro n _
    exact (integrable_map_measure hfc.aestronglyMeasurable (hg n).aemeasurable).2
      (integrable_const _)
  · intro i
    have hfc : Continuous fun z : K × (ι → ℝ) => z.2 i := (continuous_apply i).comp continuous_snd
    have hint : ∀ n, Integrable (fun z : K × (ι → ℝ) => z.2 i) ((ν.restrict (A n.1)).map (g n)) :=
      fun n => (integrable_map_measure hfc.aestronglyMeasurable (hg n).aemeasurable).2
        (integrable_const _)
    have hL : ∫ z, z.2 i ∂ρ = ∑ n : S, m n.1 * x n i := by
      rw [hρdef, integral_finsetSum_measure fun n _ => hint n]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_map (hg n).aemeasurable hfc.aestronglyMeasurable]
      simp only [hgdef, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      simp only [hmdef, Measure.real]
    have hR : ∫ t, ω (c (τ t)) i ∂ν = ∑ n : S, m n.1 * ω (c n.1) i := by
      have hfun : (fun t => ω (c (τ t)) i) =
          fun t => ∑ n ∈ Finset.range N, (A n).indicator (fun _ => ω (c n) i) t := by
        funext t
        rw [Finset.sum_eq_single (τ t)]
        · simp [hAdef]
        · intro b _ hb
          have : t ∉ A b := fun h => hb h.symm
          simp [this]
        · intro h
          exact absurd (Finset.mem_range.2 (hτN t)) h
      rw [hfun, MeasureTheory.integral_finsetSum _ fun n _ => (integrable_const _).indicator (hA n)]
      simp only [integral_indicator_const _ (hA _), smul_eq_mul]
      rw [Finset.sum_coe_sort S (fun n => m n * ω (c n) i)]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnS => ?_
      have : m n = 0 := by
        rw [hmdef, measureReal_eq_zero_iff]; exact hzero n hn hnS
      simp [hmdef] at this ⊢
      simp [this]
    rw [hL, hR]
    exact hclear i

/-- **Equilibrium distributions without transitive or complete preferences and
with infinitely many types** (distributional form, in the spirit of
Hildenbrand 1974; the finite step is Gale–Mas-Colell 1975, and the continuum
analogue of Khan–Vohra 1984 is in the individualistic, non-convex setting). Agents' types `t` lie in a compact
metric space `K` with an arbitrary Borel probability distribution `ν`. Type `t`
has a strict preference `Q t` whose graph is open jointly in `(t, x, y)`, with
convex upper sections, irreflexive and monotone (`x ≥ 0`, `y ≫ x ⇒ y ≻ x`), and
endowment `ω t ≫ 0`, continuous in `t`. Then there are prices `p` in the simplex
and a probability distribution `ρ` of types and bundles with type marginal `ν`
such that `ρ`-almost every pair `(t, x)` has `x` affordable for `t` with no
strictly better affordable bundle and exhausting the budget, the mean bundle is
integrable with `∫ x dρ ≤ ∫ ω dν`, and every good in excess supply is free. -/
theorem exists_equilibriumDistribution_openGraph [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t i, 0 < ω t i)
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ∃ (p : ι → ℝ) (ρ : Measure (K × (ι → ℝ))), p ∈ priceSimplex ι ∧ IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ budgetSet p (cost p (ω z.1)) ∧
        ∀ y ∈ budgetSet p (cost p (ω z.1)), ¬ Q z.1 y z.2) ∧
      (∀ᵐ z ∂ρ, cost p z.2 = cost p (ω z.1)) ∧
      Integrable (fun z : K × (ι → ℝ) => z.2) ρ ∧
      (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, ω t i ∂ν) ∧
      ∀ i, p i * (∫ t, ω t i ∂ν - ∫ z, z.2 i ∂ρ) = 0 := by
  classical
  have hKne : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · have := measure_univ (μ := ν)
      rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
      exact absurd this zero_ne_one
    · exact h
  -- bound on endowments
  have hsc : Continuous fun t => ∑ i, ω t i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp hω
  obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hsc.continuousOn
  set B : ℝ := ∑ i, ω t₁ i with hBdef
  have hB : ∀ t, ∑ i, ω t i ≤ B := fun t => ht₁ (mem_univ t)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => (hωpos t₁ i).le
  have hωi : ∀ t i, |ω t i| ≤ B := fun t i => by
    rw [abs_of_pos (hωpos t i)]
    exact (Finset.single_le_sum (fun j _ => (hωpos t j).le) (Finset.mem_univ i)).trans (hB t)
  -- the approximation stages
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  choose P ρ ω' hPΔ hmarg hconc hω'm hω'd hint hmean using fun k : ℕ =>
    exists_openGraphStage (K := K) hQ hconv hirr hmono hωpos ν (hεpos k)
  have hprob : ∀ k, IsProbabilityMeasure (ρ k) := fun k => by
    constructor
    have := congrArg (fun μ : Measure K => μ univ) (hmarg k)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] at this
    exact this
  have hx0 : ∀ k, ∀ᵐ z ∂(ρ k), 0 ≤ z.2 := by
    intro k
    have hc : IsClosed {z : K × (ι → ℝ) | 0 ≤ z.2} := isClosed_le continuous_const continuous_snd
    have := hconc k _ hc.measurableSet fun t t' x _ hx => hx.1
    exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun z hz => not_not.1 hz
  have hω'i : ∀ k t i, |ω' k t i| ≤ B := fun k t i => by
    obtain ⟨t', -, h⟩ := hω'd k t
    rw [h]; exact hωi t' i
  have hint1 : ∀ k i, Integrable (fun t => ω' k t i) ν := fun k i =>
    Integrable.of_bound (((measurable_pi_apply i).comp (hω'm k)).aestronglyMeasurable) B
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hω'i k t i)
  have hint2 : ∀ i, Integrable (fun t => ω t i) ν := fun i =>
    Integrable.of_bound (((continuous_apply i).comp hω).aestronglyMeasurable) B
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hωi t i)
  have hsumle : ∀ k, ∫ z, ∑ j, z.2 j ∂(ρ k) ≤ B := by
    intro k
    rw [integral_finsetSum _ fun j _ => hint k j]
    calc ∑ j, ∫ z, z.2 j ∂(ρ k) ≤ ∑ j, ∫ t, ω' k t j ∂ν :=
          Finset.sum_le_sum fun j _ => hmean k j
      _ = ∫ t, ∑ j, ω' k t j ∂ν := (integral_finsetSum _ fun j _ => hint1 k j).symm
      _ ≤ ∫ _t, B ∂ν := integral_mono (integrable_finsetSum _ fun j _ => hint1 k j)
          (integrable_const _) fun t => by
            obtain ⟨t', -, h⟩ := hω'd k t
            rw [h]; exact hB t'
      _ = B := by simp
  -- tightness: Markov's inequality on the size of bundles
  have habs : ∀ (v : ι → ℝ) j, |v j| ≤ ∑ m, |v m| := fun v j =>
    Finset.single_le_sum (f := fun m => |v m|) (fun m _ => abs_nonneg _) (Finset.mem_univ j)
  set V : K × (ι → ℝ) → ℝ := fun z => ∑ j, |z.2 j| with hVdef
  have hVc : Continuous V := by simp only [hVdef]; fun_prop
  have hV0 : ∀ z, 0 ≤ V z := fun z => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hVint : ∀ k, Integrable V (ρ k) ∧ ∫ z, V z ∂(ρ k) ≤ B := by
    intro k
    refine ⟨integrable_finsetSum _ fun j _ => (hint k j).abs, ?_⟩
    rw [integral_congr_ae ((hx0 k).mono fun z hz => show V z = ∑ j, z.2 j from
      Finset.sum_congr rfl fun j _ => abs_of_nonneg (hz j))]
    exact hsumle k
  set Rn : ℕ → ℝ := fun n => (B + 1) * ((n : ℝ) + 1) with hRn
  set Cn : ℕ → Set (K × (ι → ℝ)) := fun n => {z | V z ≤ Rn n} with hCn
  have hCnc : ∀ n, IsCompact (Cn n) := by
    intro n
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ι → ℝ) (Rn n))).of_isClosed_subset
      (isClosed_le hVc continuous_const) fun z hz => ?_
    have hR0 : 0 ≤ Rn n := by simp only [hRn]; positivity
    have hs2 : ∑ j, |z.2 j| ≤ Rn n := hz
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
    exact fun j => by rw [Real.norm_eq_abs]; exact (habs _ j).trans hs2
  have hCnm : Monotone Cn := fun a b hab z hz => by
    simp only [hCn, mem_ofPred_eq] at hz ⊢
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact add_le_add_left (Nat.cast_le.2 hab) 1
  set u : ℕ → NNReal := fun n => ((1 : ℝ) / ((n : ℝ) + 1)).toNNReal with hudef
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (continuous_real_toNNReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hudef, Function.comp_def, one_div] using this
  have hmass : ∀ k n, (ρ k).real (Cn n)ᶜ ≤ 1 / ((n : ℝ) + 1) := by
    intro k n
    have hsub : (Cn n)ᶜ ⊆ {z | Rn n ≤ V z} := fun z hz => by
      simp only [hCn, mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact hz.le
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV0) (hVint k).1 (Rn n)
    have h1 : (ρ k).real (Cn n)ᶜ ≤ (ρ k).real {z | Rn n ≤ V z} := measureReal_mono hsub
    have h2 : Rn n * (ρ k).real (Cn n)ᶜ ≤ B := by
      have hR : 0 ≤ Rn n := by simp only [hRn]; positivity
      nlinarith [(hVint k).2, measureReal_nonneg (μ := ρ k) (s := (Cn n)ᶜ)]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hx0' : 0 ≤ (ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1) :=
      mul_nonneg measureReal_nonneg (by positivity)
    have h3 : (B + 1) * ((ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1)) ≤ B := by
      have : Rn n * (ρ k).real (Cn n)ᶜ =
          (B + 1) * ((ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1)) := by simp only [hRn]; ring
      linarith
    by_contra hgt
    push Not at hgt
    nlinarith
  -- Prokhorov, jointly with prices
  set ρP : ℕ → ProbabilityMeasure (K × (ι → ℝ)) := fun k => ⟨ρ k, hprob k⟩ with hρP
  set Cρ : Set (ProbabilityMeasure (K × (ι → ℝ))) := {μ | ∀ n, μ (Cn n)ᶜ ≤ u n} with hCρ
  have hCρc : IsCompact Cρ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hCnc (Or.inr hCnm)
  have hρPC : ∀ k, ρP k ∈ Cρ := fun k n => by
    rw [← ProbabilityMeasure.toNNReal_measureReal_eq_coeFn]
    exact Real.toNNReal_le_toNNReal (hmass _ n)
  obtain ⟨⟨p, ρl⟩, ⟨hpΔ, -⟩, φ, hφ, hlim⟩ :=
    (isCompact_priceSimplex.prod hCρc).tendsto_subseq (x := fun k => (P k, ρP k))
      fun k => ⟨hPΔ k, hρPC k⟩
  have hP : Tendsto (fun k => P (φ k)) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
  have hρ : Tendsto (fun k => ρP (φ k)) atTop (𝓝 ρl) := (continuous_snd.tendsto _).comp hlim
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- type marginal
  have hmargl : (ρl : Measure (K × (ι → ℝ))).map Prod.fst = ν := by
    set νP : ProbabilityMeasure K := ⟨ν, inferInstance⟩
    have hT := ((ProbabilityMeasure.continuous_map (Ω := K × (ι → ℝ)) continuous_fst).tendsto
      ρl).comp hρ
    have hconst : ∀ k, (ρP (φ k)).map Prod.fst = νP := fun k => by
      apply Subtype.ext
      exact hmarg (φ k)
    have hT' : Tendsto (fun _ : ℕ => νP) atTop (𝓝 (ρl.map Prod.fst)) := by
      refine hT.congr fun k => ?_
      exact hconst k
    have := tendsto_nhds_unique tendsto_const_nhds hT'
    have h2 := congrArg (fun μ : ProbabilityMeasure K => (μ : Measure K)) this
    simp only [ProbabilityMeasure.toMeasure_map] at h2
    exact h2.symm
  -- the support: almost every pair is strict-budget maximal at the limit prices
  have hD : IsClosed {z : (ι → ℝ) × K × (ι → ℝ) | z.1 ∈ priceSimplex ι ∧
      z.2.2 ∈ sMax (Q z.2.1) z.1 (cost z.1 (ω z.2.1))} :=
    (isCompact_priceSimplex.isClosed.preimage continuous_fst).inter (isClosed_sMax_graph hQ hω)
  set G : ℝ → Set (K × (ι → ℝ)) := fun δ => {z | ∃ q ∈ priceSimplex ι ∩ Metric.closedBall p δ,
    ∃ t', dist z.1 t' ≤ δ ∧ z.2 ∈ sMax (Q t') q (cost q (ω t'))} with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Qs := priceSimplex ι ∩ Metric.closedBall p δ with hQs
    have hQc : IsCompact Qs := isCompact_priceSimplex.inter_right Metric.isClosed_closedBall
    have : CompactSpace Qs := isCompact_iff_compactSpace.1 hQc
    set H : Set ((Qs × K) × (K × (ι → ℝ))) := {w | dist w.2.1 w.1.2 ≤ δ ∧
      ((w.1.1 : ι → ℝ), w.1.2, w.2.2) ∈ {z : (ι → ℝ) × K × (ι → ℝ) | z.1 ∈ priceSimplex ι ∧
        z.2.2 ∈ sMax (Q z.2.1) z.1 (cost z.1 (ω z.2.1))}} with hH
    have hHc : IsClosed H := by
      have c1 : Continuous fun w : (Qs × K) × (K × (ι → ℝ)) => dist w.2.1 w.1.2 :=
        (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_fst)
      have c2 : Continuous fun w : (Qs × K) × (K × (ι → ℝ)) =>
          ((w.1.1 : ι → ℝ), w.1.2, w.2.2) :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      exact (isClosed_le c1 continuous_const).inter (hD.preimage c2)
    have hGH : G δ = Prod.snd '' H := by
      ext z
      constructor
      · rintro ⟨q, hq, t', hd, hdem⟩
        exact ⟨((⟨q, hq⟩, t'), z), ⟨hd, hq.1, hdem⟩, rfl⟩
      · rintro ⟨⟨⟨⟨q, hq⟩, t'⟩, z'⟩, ⟨hd, -, hdem⟩, rfl⟩
        exact ⟨q, hq, t', hd, hdem⟩
    rw [hGH]
    exact isClosedMap_snd_of_compactSpace H hHc
  have hGfull : ∀ δ > 0, (ρl : Measure (K × (ι → ℝ))) (G δ)ᶜ = 0 := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hev : ∀ᶠ k in atTop, (ρP (φ k) : Measure (K × (ι → ℝ))) (G δ) = 1 := by
      filter_upwards [hP (Metric.closedBall_mem_nhds p hδ), hφtop.eventually_ge_atTop N]
        with k hk hkN
      rw [← prob_compl_eq_zero_iff (hGc δ).measurableSet]
      refine hconc (φ k) (G δ) (hGc δ).measurableSet fun t t' x hdist hx => ?_
      refine ⟨P (φ k), ⟨hPΔ (φ k), hk⟩, t', ?_, hx⟩
      have : (1 : ℝ) / (φ k + 1) ≤ 1 / (N + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hkN 1
      linarith
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ (hGc δ)
    have hls1 : (atTop.limsup fun k => (ρP (φ k) : Measure (K × (ι → ℝ))) (G δ)) = 1 := by
      rw [Filter.limsup_congr hev, limsup_const]
    rw [hls1] at hls
    have h1 : (ρl : Measure (K × (ι → ℝ))) (G δ) = 1 := le_antisymm prob_le_one hls
    exact (prob_compl_eq_zero_iff (hGc δ).measurableSet).2 h1
  have hae : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))), z.2 ∈ sMax (Q z.1) p (cost p (ω z.1)) := by
    have hall : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))), ∀ m : ℕ, z ∈ G (1 / (m + 1)) :=
      ae_all_iff.2 fun m => (measure_eq_zero_iff_ae_notMem.1 (hGfull _ (hεpos m))).mono
        fun z hz => not_not.1 hz
    filter_upwards [hall] with z hz
    choose q hq t' ht' hdem using hz
    have hlim0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hqp : Tendsto q atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hq m).2) hlim0
    have htz : Tendsto t' atTop (𝓝 z.1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [dist_comm]; exact ht' m) hlim0
    have hmem := hD.mem_of_tendsto (hqp.prodMk_nhds (htz.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun m => ⟨(hq m).1, hdem m⟩)
    exact hmem.2
  -- full maximality and binding budgets
  have hsec : ∀ t x, IsOpen {y | Q t y x} := fun t x =>
    hQ.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hmax : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))), z.2 ∈ budgetSet p (cost p (ω z.1)) ∧
      ∀ y ∈ budgetSet p (cost p (ω z.1)), ¬ Q z.1 y z.2 :=
    hae.mono fun z hz => ⟨⟨hz.1, hz.2.1⟩, not_pref_of_mem_sMax (hsec z.1) hpΔ.1
      (cost_pos_of_mem_priceSimplex hpΔ (hωpos z.1)) hz⟩
  have hwal : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))), cost p z.2 = cost p (ω z.1) :=
    hae.mono fun z hz => cost_eq_of_mem_sMax (hmono z.1) hpΔ hz
  -- the mean: Fatou by truncation
  have hcoord : ∀ i, Tendsto (fun k => ∫ t, ω' k t i ∂ν) atTop (𝓝 (∫ t, ω t i ∂ν)) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδω⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hω) (η / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => ?_⟩
    have hbound : ∀ t, ‖ω' k t i - ω t i‖ ≤ η / 2 := fun t => by
      obtain ⟨t', ht', h⟩ := hω'd k t
      rw [h, Real.norm_eq_abs, ← Real.dist_eq]
      have hk' : (1 : ℝ) / (k + 1) ≤ 1 / (N + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hk 1
      have : dist t' t < δ := by rw [dist_comm]; linarith
      exact ((dist_le_pi_dist _ _ i).trans (hδω this).le)
    rw [Real.dist_eq, ← integral_sub (hint1 k i) (hint2 i)]
    have := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hbound)
    rw [show ν.real univ = 1 by simp, mul_one, Real.norm_eq_abs] at this
    linarith
  have hcut : ∀ (L : ℝ) (x : ℝ), 0 ≤ L → 0 ≤ x → max 0 (min L x) = min L x := fun L x hL hx =>
    max_eq_right (le_min hL hx)
  have hfL : ∀ (i : ι) (L : ℝ), 0 ≤ L → ∃ F : BoundedContinuousFunction (K × (ι → ℝ)) ℝ,
      ∀ z, F z = max 0 (min L (z.2 i)) := by
    intro i L hL
    refine ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun z : K × (ι → ℝ) => max 0 (min L (z.2 i)), by fun_prop⟩ L fun x y => ?_,
      fun z => rfl⟩
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor
    · linarith [le_max_left 0 (min L (x.2 i)), max_le hL (min_le_left L (y.2 i))]
    · linarith [le_max_left 0 (min L (y.2 i)), max_le hL (min_le_left L (x.2 i))]
  have hxl : ∀ i, Integrable (fun z : K × (ι → ℝ) => z.2 i) (ρl : Measure (K × (ι → ℝ))) ∧
      ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ))) ≤ ∫ t, ω t i ∂ν := by
    intro i
    refine DistExistence.integrable_and_integral_le_of_min ((measurable_pi_apply i).comp measurable_snd)
      (hae.mono fun z hz => hz.1 i) fun L => ?_
    obtain ⟨F, hF⟩ := hfL i L (Nat.cast_nonneg L)
    have hcongr : (fun z : K × (ι → ℝ) => min (L : ℝ) (z.2 i)) =ᵐ[(ρl : Measure _)]
        fun z => F z := by
      filter_upwards [hae] with z hz
      rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz.1 i)]
    rw [integral_congr_ae hcongr]
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) F
    refine le_of_tendsto_of_tendsto' h1 ((hcoord i).comp hφtop) fun k => ?_
    show ∫ z, F z ∂(ρ (φ k)) ≤ ∫ t, ω' (φ k) t i ∂ν
    calc ∫ z, F z ∂(ρ (φ k)) ≤ ∫ z, z.2 i ∂(ρ (φ k)) :=
          integral_mono_ae (F.integrable _) (hint _ i) ((hx0 _).mono fun z hz => by
            rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz i)]; exact min_le_right _ _)
      _ ≤ ∫ t, ω' (φ k) t i ∂ν := hmean _ i
  have hel : ∀ i, Integrable (fun z : K × (ι → ℝ) => ω z.1 i) (ρl : Measure (K × (ι → ℝ))) ∧
      ∫ z, ω z.1 i ∂(ρl : Measure (K × (ι → ℝ))) = ∫ t, ω t i ∂ν := by
    intro i
    have hm : AEStronglyMeasurable (fun t : K => ω t i)
        ((ρl : Measure (K × (ι → ℝ))).map Prod.fst) :=
      ((continuous_apply i).comp hω).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure hm measurable_fst.aemeasurable).1 (by rw [hmargl]; exact hint2 i)
    · rw [← integral_map measurable_fst.aemeasurable hm, hmargl]
  have hsum : ∑ i, p i * ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ))) =
      ∑ i, p i * ∫ t, ω t i ∂ν := by
    have h1 : ∫ z, cost p z.2 ∂(ρl : Measure (K × (ι → ℝ))) =
        ∑ i, p i * ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ))) := by
      simp only [cost]
      rw [integral_finsetSum _ fun i _ => (hxl i).1.const_mul (p i)]
      simp only [integral_const_mul]
    have h2 : ∫ z, cost p (ω z.1) ∂(ρl : Measure (K × (ι → ℝ))) = ∑ i, p i * ∫ t, ω t i ∂ν := by
      simp only [cost]
      rw [integral_finsetSum _ fun i _ => (hel i).1.const_mul (p i)]
      simp only [integral_const_mul, (hel _).2]
    rw [← h1, ← h2]
    exact integral_congr_ae hwal
  have hterm : ∀ i ∈ Finset.univ,
      0 ≤ p i * (∫ t, ω t i ∂ν - ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ)))) := fun i _ =>
    mul_nonneg (hpΔ.1 i) (sub_nonneg.2 (hxl i).2)
  have hzero : ∑ i, p i * (∫ t, ω t i ∂ν - ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ)))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, sub_self]
  have hfd := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hzero
  exact ⟨p, ρl, hpΔ, inferInstance, hmargl, hmax, hwal, integrable_pi_iff.2 fun i => (hxl i).1,
    fun i => (hxl i).2, fun i => hfd i (Finset.mem_univ i)⟩

/-! ### Witness: a continuum of distinct cyclic preferences -/

/-- The direction field of type `t`: `v_t(x) = (1, 1/2 + x₀²/4 + t/8)`. -/
def cycVt (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 1 / 2 + x 0 ^ 2 / 4 + t / 8]

/-- Type `t`'s cyclic strict preference: `y ≻_t x ⟺ v_t(x)·x < v_t(x)·y`. -/
def cycQ (t : unitInterval) (y x : Fin 2 → ℝ) : Prop := cost (cycVt t x) x < cost (cycVt t x) y

theorem cycQ_iff {t : unitInterval} {x y : Fin 2 → ℝ} :
    cycQ t y x ↔ x 0 + (1 / 2 + x 0 ^ 2 / 4 + (t : ℝ) / 8) * x 1 <
      y 0 + (1 / 2 + x 0 ^ 2 / 4 + (t : ℝ) / 8) * y 1 := by
  simp [cycQ, cost, cycVt, Fin.sum_univ_two]

theorem isOpen_cycQ :
    IsOpen {w : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) | cycQ w.1 w.2.2 w.2.1} := by
  have : {w : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) | cycQ w.1 w.2.2 w.2.1} =
      {w | w.2.1 0 + (1 / 2 + w.2.1 0 ^ 2 / 4 + (w.1 : ℝ) / 8) * w.2.1 1 <
        w.2.2 0 + (1 / 2 + w.2.1 0 ^ 2 / 4 + (w.1 : ℝ) / 8) * w.2.2 1} := by
    ext w; exact cycQ_iff
  rw [this]
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem convex_cycQ (t : unitInterval) (x : Fin 2 → ℝ) : Convex ℝ {y | cycQ t y x} := by
  intro y1 h1 y2 h2 a b ha hb hab
  exact convex_costGt (cycVt t x) (cost (cycVt t x) x) h1 h2 ha hb hab

theorem irrefl_cycQ (t : unitInterval) (x : Fin 2 → ℝ) : ¬ cycQ t x x := lt_irrefl _

theorem mono_cycQ (t : unitInterval) (x y : Fin 2 → ℝ) (_ : 0 ≤ x) (h : ∀ i, x i < y i) :
    cycQ t y x := by
  rw [cycQ_iff]
  have hk : 0 < 1 / 2 + x 0 ^ 2 / 4 + (t : ℝ) / 8 := by have := t.2.1; positivity
  nlinarith [h 0, h 1]

/-- **Every type's preference cycles**: `(1,1) ≻ (0,2)`, `(2,0) ≻ (1,1)`, `(0,2) ≻ (2,0)`. -/
theorem cycQ_cycle (t : unitInterval) :
    cycQ t ![1, 1] ![0, 2] ∧ cycQ t ![2, 0] ![1, 1] ∧ cycQ t ![0, 2] ![2, 0] := by
  have h0 := t.2.1
  have h1 := t.2.2
  refine ⟨?_, ?_, ?_⟩ <;> rw [cycQ_iff] <;> norm_num <;> nlinarith

/-- Hence no type's preference has a utility representation. -/
theorem cycQ_no_utility (t : unitInterval) :
    ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ∀ x y, cycQ t y x → u x < u y := by
  rintro ⟨u, hu⟩
  obtain ⟨h1, h2, h3⟩ := cycQ_cycle t
  linarith [hu _ _ h1, hu _ _ h2, hu _ _ h3]

/-- The types are **pairwise distinct**. -/
theorem cycQ_injective : Function.Injective cycQ := by
  have key : ∀ t t' : unitInterval, (t : ℝ) < t' → cycQ t ≠ cycQ t' := by
    intro t t' hlt h
    have h2 := congrFun (congrFun h ![1 / 2 + (t' : ℝ) / 8, -1]) 0
    simp only [cycQ_iff] at h2
    norm_num at h2
    linarith
  intro t t' h
  rcases lt_trichotomy (t : ℝ) t' with hlt | heq | hgt
  · exact absurd h (key t t' hlt)
  · exact Subtype.ext heq
  · exact absurd h.symm (key t' t hgt)

/-- Endowment of type `t`: `(1 + t, 2 - t)`. -/
def cycOmega (t : unitInterval) : Fin 2 → ℝ := ![1 + (t : ℝ), 2 - (t : ℝ)]

theorem continuous_cycOmega : Continuous cycOmega := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [cycOmega]; fun_prop
  · simp only [cycOmega]; fun_prop

theorem cycOmega_pos (t : unitInterval) (i : Fin 2) : 0 < cycOmega t i := by
  have h0 := t.2.1
  have h1 := t.2.2
  fin_cases i <;> simp [cycOmega] <;> linarith

/-- **Witness**: a continuum of pairwise distinct types `t ∈ [0, 1]`
(the types differ in preference, not only in endowment), distributed by Lebesgue
(volume) measure, each with a cyclic preference (no utility representation) and
endowment `(1 + t, 2 - t)`: an equilibrium distribution exists. -/
theorem cycQ_exists_equilibriumDistribution :
    ∃ (p : Fin 2 → ℝ) (ρ : Measure (unitInterval × (Fin 2 → ℝ))), p ∈ priceSimplex (Fin 2) ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = (volume : Measure unitInterval) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ budgetSet p (cost p (cycOmega z.1)) ∧
        ∀ y ∈ budgetSet p (cost p (cycOmega z.1)), ¬ cycQ z.1 y z.2) ∧
      (∀ᵐ z ∂ρ, cost p z.2 = cost p (cycOmega z.1)) ∧
      Integrable (fun z : unitInterval × (Fin 2 → ℝ) => z.2) ρ ∧
      (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, cycOmega t i) ∧
      ∀ i, p i * ((∫ t, cycOmega t i) - ∫ z, z.2 i ∂ρ) = 0 :=
  exists_equilibriumDistribution_openGraph isOpen_cycQ convex_cycQ irrefl_cycQ mono_cycQ
    continuous_cycOmega cycOmega_pos volume

end OpenGraph

end Econ
