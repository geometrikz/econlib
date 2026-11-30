/-
# Equilibrium distributions with infinitely many types

Hildenbrand (1974, *Core and Equilibria of a Large Economy*, §2.1) and
Hart–Hildenbrand–Kohlberg (1974) describe a large economy by a **distribution of
agents' characteristics** rather than by a map from a named population. Here a
type `t` ranges over a compact metric space `K`; type `t` has utility `U t`
(jointly continuous in `(t, x)`, strongly monotone, **not necessarily
quasiconcave**) and endowment `ω t ≫ 0` (continuous in `t`). The economy is a
Borel probability measure `ν` on `K`, which may have a continuum of distinct
types and no atoms.

An **equilibrium distribution** is a price `p ≫ 0` and a probability measure `ρ`
on `K × ℝ^ι` (types and bundles) such that:

* the type marginal of `ρ` is `ν` (every agent appears, with the right weight);
* `ρ`-almost every pair `(t, x)` has `x` in type `t`'s demand at `p`;
* demand balances supply on average: `∫ x dρ = ∫ ω dν`.

## Main result

* `exists_equilibriumDistribution`: every such economy has an equilibrium
  distribution. No convexity of preferences is needed; the averaging over the
  population convexifies aggregate demand.

## Proof

1. Partition `K` into finitely many measurable cells of diameter `< ε`
   (`exists_cells`), replace each cell by a representative type, and apply the
   finite-type convexified existence theorem
   (`AumannExistence.exists_convexifiedEquilibrium`). Spreading each cell's
   mixture of demanded bundles over the cell gives a stage distribution
   (`exists_stage`): its type marginal is `ν`, it is concentrated on bundles
   demanded by types within `ε`, and its mean equals the mean of a perturbed
   endowment.
2. Prices stay uniformly away from the boundary of the simplex, because demand
   explodes near a free good uniformly over compact `K`
   (`eventually_lt_sum_of_mem_demand`); so demanded bundles lie in a fixed box.
3. Prokhorov: the stage distributions live on a compact set of probability
   measures, so a subsequence converges weakly together with the prices.
   Weak convergence passes the marginal and the mean to the limit (bounded
   continuous test functions suffice on the box).
4. Support: the demand graph is closed (`isClosed_demand_graph`, Berge), so by
   the portmanteau theorem the limit is concentrated on demand pairs at the
   limit price.

## Witness

`uTilt_exists_equilibriumDistribution`: types `t ∈ [0,1]`, uniformly
distributed (Lebesgue measure, no atoms), with utility `x₀² + x₁² + t x₀`
(pairwise distinct preferences, `prefOf_uTilt_injective`; strongly monotone; not quasiconcave,
`not_quasiconcaveOn_uTilt`) and endowment `(1, 1)`.

## Scope

This is the distributional form of existence, under stronger hypotheses than
Hildenbrand's: the type space is compact metric, utilities depend jointly
continuously on the type, every type is strongly monotone, and every
endowment is strictly positive and continuous in the type (hence bounded);
Hildenbrand needs only a positive mean endowment. Realizing an equilibrium
distribution as an individual allocation `a ↦ x a` on a nonatomic measurable
population (Hildenbrand 1974, §2.1, via a measurable selection) is not
formalized here. Core equivalence for general measurable populations, including
infinitely many types, is `AumannCore`.
-/
module

public import EconLean.GE.ApproximateEquilibrium
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset

variable {ι : Type*} [Fintype ι]

/-- **Demand is homogeneous of degree zero** in prices when wealth is the value
of an endowment. -/
theorem demand_smul {R : (ι → ℝ) → (ι → ℝ) → Prop} {c : ℝ} (hc : 0 < c) (p ω : ι → ℝ) :
    demand R (c • p) (cost (c • p) ω) = demand R p (cost p ω) := by
  have hb : budgetSet (c • p) (cost (c • p) ω) = budgetSet p (cost p ω) := by
    ext x
    simp only [budgetSet, mem_ofPred_eq, cost_smul_left, mul_le_mul_iff_of_pos_left hc]
  ext x
  simp only [demand, mem_ofPred_eq, hb]

/-- At prices in the simplex, a strictly positive bundle has positive value. -/
theorem cost_pos_of_mem_priceSimplex {p v : ι → ℝ} (hp : p ∈ priceSimplex ι)
    (hv : ∀ i, 0 < v i) : 0 < cost p v := by
  by_contra h
  replace h := not_lt.1 h
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => p i * v i)
    (fun i _ => mul_nonneg (hp.1 i) (hv i).le)).1 (le_antisymm h
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hv i).le))
  have hp0 : ∀ i, p i = 0 := fun i =>
    (mul_eq_zero.1 (hterms i (mem_univ i))).resolve_right (hv i).ne'
  have := hp.2
  simp [hp0] at this

variable {K : Type*} [TopologicalSpace K]

/-- **Demand explodes near a free good, uniformly over a compact set of
types**, assuming only that every type has positive wealth at `p`. -/
theorem eventually_lt_sum_of_mem_demand_of_cost_pos [CompactSpace K] [DecidableEq ι]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, StronglyMonotone (prefOf (U t))) {ω : K → ι → ℝ} (hω : Continuous ω)
    {p : ι → ℝ} (hwpos : ∀ t, 0 < cost p (ω t)) {i : ι}
    (hpi : p i = 0) (B : ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ t d, d ∈ demand (prefOf (U t)) q (cost q (ω t)) → B < ∑ j, d j := by
  set KB : Set (ι → ℝ) := {d | 0 ≤ d ∧ ∑ j, d j ≤ B} with hKBdef
  have hKBsub : KB ⊆ Icc 0 (fun _ => B) := fun d hd =>
    ⟨hd.1, fun j => (Finset.single_le_sum (fun k _ => hd.1 k) (mem_univ j)).trans hd.2⟩
  have hKBcl : IsClosed KB :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have hKB : IsCompact KB := isCompact_Icc.of_isClosed_subset hKBcl hKBsub
  have hC : IsCompact ((univ : Set K) ×ˢ KB) := isCompact_univ.prod hKB
  have hcost : Continuous fun z : (ι → ℝ) × (ι → ℝ) => cost z.1 z.2 := by
    unfold cost; fun_prop
  have hwc : Continuous fun z : (ι → ℝ) × (K × (ι → ℝ)) => cost z.1 (ω z.2.1) :=
    hcost.comp (continuous_fst.prodMk (hω.comp (continuous_fst.comp continuous_snd)))
  have hdc : Continuous fun z : (ι → ℝ) × (K × (ι → ℝ)) => cost z.1 z.2.2 :=
    hcost.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have key : ∀ y ∈ (univ : Set K) ×ˢ KB, ∀ᶠ z : (ι → ℝ) × (K × (ι → ℝ)) in 𝓝 (p, y),
      z.2.2 ∉ demand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1)) := by
    rintro ⟨t₀, d₀⟩ ⟨-, hd0, hdB⟩
    have hw0 : 0 < cost p (ω t₀) := hwpos t₀
    by_cases hcase : cost p d₀ ≤ cost p (ω t₀)
    · set d₁ : ι → ℝ := d₀ + Pi.single i 1 with hd₁
      have he0 : (0 : ι → ℝ) ≤ Pi.single i 1 := by
        intro j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      have hne : d₀ ≠ d₁ := by
        intro h
        have := congrFun h i
        simp [hd₁] at this
      have hlt : U t₀ d₀ < U t₀ d₁ :=
        lt_of_not_ge (hmono t₀ d₀ d₁ hd0 (le_add_of_nonneg_right he0) hne).2
      have hev : ∀ᶠ s in 𝓝 (1 : ℝ), U t₀ d₀ < U t₀ (s • d₁) := by
        have hc1 : ContinuousAt (fun s : ℝ => U t₀ (s • d₁)) 1 :=
          ((hU.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousAt :
            ContinuousAt (fun s : ℝ => Function.uncurry U (t₀, s • d₁)) 1)
        have : U t₀ d₀ < (fun s : ℝ => U t₀ (s • d₁)) 1 := by simpa using hlt
        exact hc1.eventually (lt_mem_nhds this)
      obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
      set s : ℝ := max (1 / 2) (1 - ε / 2) with hs
      have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
      have hs0 : 0 ≤ s := le_max_of_le_left (by norm_num)
      have hsd : dist s 1 < ε := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor
        · linarith
        · have : 1 - ε / 2 ≤ s := le_max_right _ _
          linarith
      set y : ι → ℝ := s • d₁ with hy
      have huy : U t₀ d₀ < U t₀ y := hεP hsd
      have hy0 : 0 ≤ y := smul_nonneg hs0 (add_nonneg hd0 he0)
      have hcy : cost p y < cost p (ω t₀) := by
        have h1 : cost p y = s * cost p d₀ := by
          rw [hy, cost_smul_right, hd₁, cost_add_right, AumannExistence.cost_single, hpi,
            add_zero]
        rw [h1]
        calc s * cost p d₀ ≤ s * cost p (ω t₀) := mul_le_mul_of_nonneg_left hcase hs0
          _ < cost p (ω t₀) := by nlinarith
      have hA : ∀ᶠ z : (ι → ℝ) × (K × (ι → ℝ)) in 𝓝 (p, (t₀, d₀)),
          cost z.1 y < cost z.1 (ω z.2.1) :=
        ContinuousAt.eventually_lt (f := fun z : (ι → ℝ) × (K × (ι → ℝ)) => cost z.1 y)
          (by unfold cost; fun_prop) hwc.continuousAt hcy
      have hB : ∀ᶠ z : (ι → ℝ) × (K × (ι → ℝ)) in 𝓝 (p, (t₀, d₀)),
          U z.2.1 z.2.2 < U z.2.1 y := by
        have h1 : Continuous fun z : (ι → ℝ) × (K × (ι → ℝ)) => U z.2.1 z.2.2 :=
          hU.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
        have h2 : Continuous fun z : (ι → ℝ) × (K × (ι → ℝ)) => U z.2.1 y :=
          hU.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
        exact ContinuousAt.eventually_lt h1.continuousAt h2.continuousAt huy
      filter_upwards [hA, hB] with z hzA hzB hd
      exact absurd (hd.2 y ⟨hy0, hzA.le⟩) (not_le.2 hzB)
    · replace hcase := not_le.1 hcase
      have hA : ∀ᶠ z : (ι → ℝ) × (K × (ι → ℝ)) in 𝓝 (p, (t₀, d₀)),
          cost z.1 (ω z.2.1) < cost z.1 z.2.2 :=
        ContinuousAt.eventually_lt hwc.continuousAt hdc.continuousAt hcase
      filter_upwards [hA] with z hz hd
      exact absurd hd.1.2 (not_le.2 hz)
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun q y => y.2 ∉ demand (prefOf (U y.1)) q (cost q (ω y.1))) key] with q hq t d hd
  by_contra hle
  replace hle := not_lt.1 hle
  exact hq (t, d) ⟨mem_univ t, hd.1.1, hle⟩ hd

/-- **Demand explodes near a free good, uniformly over a compact set of
types.** Utilities `U t` depend jointly continuously on the type `t` and the
bundle, are strongly monotone, and endowments `ω t ≫ 0` depend continuously on
`t`. If good `i` is free at `p` in the simplex, then for prices near `p` every
type's demanded bundles have total quantity above any given `B`. -/
theorem eventually_lt_sum_of_mem_demand [CompactSpace K] [DecidableEq ι]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, StronglyMonotone (prefOf (U t))) {ω : K → ι → ℝ} (hω : Continuous ω)
    (hωpos : ∀ t, PositivePrices (ω t)) {p : ι → ℝ} (hp : p ∈ priceSimplex ι) {i : ι}
    (hpi : p i = 0) (B : ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ t d, d ∈ demand (prefOf (U t)) q (cost q (ω t)) → B < ∑ j, d j :=
  eventually_lt_sum_of_mem_demand_of_cost_pos hU hmono hω
    (fun t => cost_pos_of_mem_priceSimplex hp (hωpos t)) hpi B

/-- **The demand graph is closed** for nonnegative (possibly zero) endowments. -/
theorem isClosed_demand_graph_of_nonneg [Nonempty ι] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) {ω : K → ι → ℝ} (hω : Continuous ω)
    (hω0 : ∀ t, 0 ≤ ω t) {P : Set (ι → ℝ)} (hP : IsClosed P)
    (hPpos : ∀ q ∈ P, PositivePrices q) :
    IsClosed {z : (ι → ℝ) × K × (ι → ℝ) |
      z.1 ∈ P ∧ z.2.2 ∈ demand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))} := by
  set S := {z : (ι → ℝ) × K × (ι → ℝ) |
      z.1 ∈ P ∧ z.2.2 ∈ demand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))} with hS
  have hcost : Continuous fun z : (ι → ℝ) × (ι → ℝ) => cost z.1 z.2 := by
    unfold cost; fun_prop
  have hwc : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => cost z.1 (ω z.2.1) :=
    hcost.comp (continuous_fst.prodMk (hω.comp (continuous_fst.comp continuous_snd)))
  have hdc : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => cost z.1 z.2.2 :=
    hcost.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  set C := {z : (ι → ℝ) × K × (ι → ℝ) |
      z.1 ∈ P ∧ 0 ≤ z.2.2 ∧ cost z.1 z.2.2 ≤ cost z.1 (ω z.2.1)} with hCdef
  have hCcl : IsClosed C :=
    (hP.preimage continuous_fst).inter
      ((isClosed_le (continuous_const (y := (0 : ι → ℝ)))
          (continuous_snd.comp continuous_snd)).inter
        (isClosed_le hdc hwc))
  have hSC : S ⊆ C := fun z hz => ⟨hz.1, hz.2.1.1, hz.2.1.2⟩
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨hzP, hx0, hbud⟩ := closure_minimal hSC hCcl hz
  obtain ⟨q, t, x⟩ := z
  refine ⟨hzP, ⟨hx0, hbud⟩, fun y hy => ?_⟩
  show U t y ≤ U t x
  by_contra hlt
  replace hlt := not_le.1 hlt
  -- at zero wealth only the zero bundle is affordable
  have hzero : ∀ v : ι → ℝ, 0 ≤ v → cost q v ≤ 0 → v = 0 := by
    intro v hv hc
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => q i * v i)
      (fun i _ => mul_nonneg (hPpos q hzP i).le (hv i))).1 (le_antisymm hc
        (Finset.sum_nonneg fun i _ => mul_nonneg (hPpos q hzP i).le (hv i)))
    funext i
    exact (mul_eq_zero.1 (hterms i (mem_univ i))).resolve_left (hPpos q hzP i).ne'
  have hw0 : 0 < cost q (ω t) := by
    rcases (Finset.sum_nonneg fun i _ => mul_nonneg (hPpos q hzP i).le (hω0 t i) :
      0 ≤ cost q (ω t)).lt_or_eq with h | h
    · exact h
    · have hx' := hzero x hx0 (h ▸ hbud)
      have hy' := hzero y hy.1 (h ▸ hy.2)
      rw [hx', hy'] at hlt
      exact absurd hlt (lt_irrefl _)
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), U t x < U t (s • y) := by
    have hc1 : ContinuousAt (fun s : ℝ => U t (s • y)) 1 :=
      ((hU.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousAt :
        ContinuousAt (fun s : ℝ => Function.uncurry U (t, s • y)) 1)
    have : U t x < (fun s : ℝ => U t (s • y)) 1 := by simpa using hlt
    exact hc1.eventually (lt_mem_nhds this)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  set s : ℝ := max (1 / 2) (1 - ε / 2) with hs
  have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
  have hs0 : 0 ≤ s := le_max_of_le_left (by norm_num)
  have hsd : dist s 1 < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · have : 1 - ε / 2 ≤ s := le_max_right _ _
      linarith
  have hu : U t x < U t (s • y) := hεP hsd
  have hcy : cost q (s • y) < cost q (ω t) := by
    rw [cost_smul_right]
    have := hy.2
    nlinarith
  set N := {z' : (ι → ℝ) × K × (ι → ℝ) | cost z'.1 (s • y) < cost z'.1 (ω z'.2.1) ∧
    U z'.2.1 z'.2.2 < U z'.2.1 (s • y)} with hN
  have hNo : IsOpen N := by
    refine (isOpen_lt (f := fun z' : (ι → ℝ) × K × (ι → ℝ) => cost z'.1 (s • y)) ?_ hwc).inter
      (isOpen_lt (f := fun z' : (ι → ℝ) × K × (ι → ℝ) => U z'.2.1 z'.2.2)
        (g := fun z' : (ι → ℝ) × K × (ι → ℝ) => U z'.2.1 (s • y)) ?_ ?_)
    · exact hcost.comp (continuous_fst.prodMk continuous_const)
    · exact hU.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    · exact hU.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  obtain ⟨z', ⟨hz'1, hz'2⟩, hz'S⟩ := mem_closure_iff.1 hz N hNo ⟨hcy, hu⟩
  exact absurd (hz'S.2.2 (s • y) ⟨smul_nonneg hs0 hy.1, hz'1.le⟩) (not_le.2 hz'2)

/-- **The demand graph is closed jointly in prices, types and bundles** on any
closed set `P` of strictly positive prices (no convexity needed). -/
theorem isClosed_demand_graph [Nonempty ι] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) {ω : K → ι → ℝ} (hω : Continuous ω)
    (hωpos : ∀ t, PositivePrices (ω t)) {P : Set (ι → ℝ)} (hP : IsClosed P)
    (hPpos : ∀ q ∈ P, PositivePrices q) :
    IsClosed {z : (ι → ℝ) × K × (ι → ℝ) |
      z.1 ∈ P ∧ z.2.2 ∈ demand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))} :=
  isClosed_demand_graph_of_nonneg hU hω (fun t i => (hωpos t i).le) hP hPpos

/-- **Cells of small diameter.** A compact metric space has a measurable map
`τ` into `{0, …, N - 1}` and centres `c n` with every point within `ε` of the
centre of its cell. -/
theorem exists_cells {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → K) (τ : K → ℕ), Measurable τ ∧ (∀ t, τ t < N) ∧
      ∀ t, dist t (c (τ t)) < ε := by
  classical
  obtain ⟨S, -, hSfin, hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := K)) hε
  set L := hSfin.toFinset.toList with hL
  set c : ℕ → K := fun n => L.getD n (Classical.arbitrary K) with hc
  have hex : ∀ t : K, ∃ n, n < L.length ∧ dist t (c n) < ε := by
    intro t
    obtain ⟨x, hxS, hx⟩ := mem_iUnion₂.1 (hcover (mem_univ t))
    have hxL : x ∈ L := by simp [hL, hxS]
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hxL
    refine ⟨n, hn, ?_⟩
    have : c n = L[n] := by simp [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    rw [this]
    exact hx
  refine ⟨L.length, c, fun t => Nat.find (hex t), ?_, fun t => (Nat.find_spec (hex t)).1,
    fun t => (Nat.find_spec (hex t)).2⟩
  refine measurable_find hex fun n => ?_
  by_cases hn : n < L.length
  · simp only [hn, true_and]
    exact Metric.isOpen_ball.measurableSet
  · simp [hn]

open MeasureTheory in
/-- **One approximation stage.** Group the types into cells of diameter `< ε`,
solve the finite economy of cell centres (`exists_convexifiedEquilibrium`,
no convexity), and spread each cell's mass over the demanded bundles of its
convex combination. The result is a probability distribution `ρ` on
types × bundles with type marginal `ν`, concentrated on pairs `(t, x)` with
`x` demanded by a type within `ε` of `t`, whose mean bundle is the mean of a
cellwise-constant approximation `ω'` of the endowment map. Prices are
normalized to the simplex and bounded below by the uniform floor `π`. -/
theorem exists_stage [Nonempty ι] [DecidableEq ι] {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hωpos : ∀ t, PositivePrices (ω t))
    (ν : Measure K) [IsProbabilityMeasure ν] {B π : ℝ} (hB : ∀ t, ∑ i, ω t i ≤ B)
    (hπ : ∀ q ∈ priceSimplex ι, (∃ t d, d ∈ demand (prefOf (U t)) q (cost q (ω t)) ∧
      ∑ j, d j ≤ B) → ∀ i, π ≤ q i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ι → ℝ) (ρ : Measure (K × (ι → ℝ))) (ω' : K → ι → ℝ),
      p ∈ priceSimplex ι ∧ (∀ i, π ≤ p i) ∧ ρ.map Prod.fst = ν ∧
      (∀ F, MeasurableSet F → (∀ t t' x, dist t t' < ε →
        x ∈ demand (prefOf (U t')) p (cost p (ω t')) → (t, x) ∈ F) → ρ Fᶜ = 0) ∧
      Measurable ω' ∧ (∀ t, ∃ t', dist t t' < ε ∧ ω' t = ω t') ∧
      (∀ i, Integrable (fun z : K × (ι → ℝ) => z.2 i) ρ) ∧
      ∀ i, ∫ z, z.2 i ∂ρ = ∫ t, ω' t i ∂ν := by
  classical
  obtain ⟨N, c, τ, hτ, hτN, hτd⟩ := exists_cells (K := K) hε
  set A : ℕ → Set K := fun n => τ ⁻¹' {n} with hAdef
  have hA : ∀ n, MeasurableSet (A n) := fun n => hτ (measurableSet_singleton n)
  have hAdisj : PairwiseDisjoint (↑(range N) : Set ℕ) A := by
    intro a _ b _ hab
    exact Set.disjoint_left.2 fun t h1 h2 => hab (h1.symm.trans h2)
  have hpart : ∀ s, MeasurableSet s → ν s = ∑ n ∈ range N, ν (s ∩ A n) := by
    intro s hs
    have hU' : s = ⋃ n ∈ range N, s ∩ A n := by
      ext t
      simp only [mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop]
      exact ⟨fun h => ⟨τ t, hτN t, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    conv_lhs => rw [hU']
    exact measure_biUnion_finset (fun a ha b hb hab => (hAdisj ha hb hab).mono
      inter_subset_right inter_subset_right) fun n _ => hs.inter (hA n)
  set m : ℕ → ℝ := fun n => ν.real (A n) with hmdef
  have hm0 : ∀ n, 0 ≤ m n := fun n => measureReal_nonneg
  have hm1 : ∑ n ∈ range N, m n = 1 := by
    have h := hpart univ MeasurableSet.univ
    simp only [Set.univ_inter, measure_univ] at h
    have : ∑ n ∈ range N, m n = (∑ n ∈ range N, ν (A n)).toReal := by
      rw [ENNReal.toReal_sum fun n _ => measure_ne_top ν _]; rfl
    rw [this, ← h]; simp
  set S := (range N).filter fun n => 0 < m n with hSdef
  have hS1 : ∑ n ∈ S, m n = 1 := by
    rw [hSdef, Finset.sum_filter_of_ne fun n _ h => lt_of_le_of_ne (hm0 n) (Ne.symm h), hm1]
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS1
    exact zero_ne_one hS1
  have : Nonempty S := hSne.coe_sort
  have hmS : ∀ n : S, 0 < m n.1 := fun n => (Finset.mem_filter.1 n.2).2
  -- the finite economy of cell centres
  obtain ⟨p0, xbar, hp0, hx0, hclear⟩ :=
    AumannExistence.exists_convexifiedEquilibrium (T := S) (fun n => m n.1) hmS
      (u := fun n => U (c n.1)) (fun n => hU.comp (continuous_const.prodMk continuous_id))
      (fun n => hmono (c n.1)) (ω := fun n => ω (c n.1)) (fun n => hωpos (c n.1))
  -- normalize prices
  set s0 : ℝ := ∑ i, p0 i with hs0
  have hs0pos : 0 < s0 := Finset.sum_pos (fun i _ => hp0 i) univ_nonempty
  set p : ι → ℝ := s0⁻¹ • p0 with hpdef
  have hpΔ : p ∈ priceSimplex ι := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hpdef, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonneg (inv_nonneg.2 hs0pos.le) (hp0 i).le
    · simp only [hpdef, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hs0]
      exact inv_mul_cancel₀ hs0pos.ne'
  have hx : ∀ n : S, xbar n ∈ convexHull ℝ (demand (prefOf (U (c n.1))) p (cost p (ω (c n.1)))) :=
    fun n => by rw [hpdef, demand_smul (inv_pos.2 hs0pos)]; exact hx0 n
  have hSsum : ∀ f : ℕ → ℝ, ∑ n : S, f n.1 = ∑ n ∈ S, f n := fun f => Finset.sum_coe_sort S f
  -- the price floor applies
  have hnot : ∃ t d, d ∈ demand (prefOf (U t)) p (cost p (ω t)) ∧ ∑ j, d j ≤ B := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have hgt : ∀ n : S, B < ∑ j, xbar n j := fun n => by
      have : xbar n ∈ {v : ι → ℝ | B < cost (fun _ => 1) v} :=
        convexHull_min (fun d hd => by
          show B < cost (fun _ => 1) d
          rw [← AumannExistence.sum_eq_cost_one]
          exact h _ d hd) (AumannExistence.convex_lt_cost _ B) (hx n)
      rw [AumannExistence.sum_eq_cost_one]; exact this
    have hlhs : ∑ n : S, m n.1 * ∑ j, xbar n j = ∑ n : S, m n.1 * ∑ j, ω (c n.1) j := by
      have := congrArg (fun v : ι → ℝ => ∑ j, v j) hclear
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_comm] at this
      conv at this => rhs; rw [Finset.sum_comm]
      simpa only [Finset.mul_sum] using this
    have h1 : B < ∑ n : S, m n.1 * ∑ j, xbar n j := by
      have : ∑ n : S, m n.1 * B < ∑ n : S, m n.1 * ∑ j, xbar n j :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty fun n _ => mul_lt_mul_of_pos_left (hgt n) (hmS n)
      rw [← Finset.sum_mul, hSsum m, hS1, one_mul] at this
      exact this
    have h2 : ∑ n : S, m n.1 * ∑ j, ω (c n.1) j ≤ B := by
      have : ∑ n : S, m n.1 * ∑ j, ω (c n.1) j ≤ ∑ n : S, m n.1 * B :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hB _) (hmS n).le
      rw [← Finset.sum_mul, hSsum m, hS1, one_mul] at this
      exact this
    linarith
  have hπp : ∀ i, π ≤ p i := hπ p hpΔ hnot
  -- Carathéodory: each mean bundle is a convex combination of demanded bundles
  have hne : ∀ n : S, (demand (prefOf (U (c n.1))) p (cost p (ω (c n.1)))).Nonempty := fun n => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hx n
    rw [h, convexHull_empty] at this
    exact this
  choose w z hw0 hw1 hz hwz using fun n : S => exists_fin_convexComb (hne n) (hx n)
  -- the distribution on types × bundles
  set g : S → Fin (Module.finrank ℝ (ι → ℝ) + 1) → K → K × (ι → ℝ) :=
    fun n l t => (t, z n l) with hgdef
  have hg : ∀ n l, Measurable (g n l) := fun n l => measurable_id.prodMk measurable_const
  set ρ : Measure (K × (ι → ℝ)) := ∑ n : S, ∑ l, ENNReal.ofReal (w n l) •
    (ν.restrict (A n.1)).map (g n l) with hρdef
  have hρapply : ∀ F, MeasurableSet F → ρ F =
      ∑ n : S, ∑ l, ENNReal.ofReal (w n l) * ν (g n l ⁻¹' F ∩ A n.1) := by
    intro F hF
    simp only [hρdef, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (hg _ _) hF, Measure.restrict_apply (hg _ _ hF)]
  have hwsum : ∀ n : S, ∑ l, ENNReal.ofReal (w n l) = 1 := fun n => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hw0 n l, hw1 n, ENNReal.ofReal_one]
  have hzero : ∀ n, n ∈ range N → n ∉ S → ν (A n) = 0 := fun n hn hnS => by
    have : ¬ 0 < m n := fun h => hnS (Finset.mem_filter.2 ⟨hn, h⟩)
    have h0 : m n = 0 := le_antisymm (not_lt.1 this) (hm0 n)
    rwa [hmdef, measureReal_eq_zero_iff] at h0
  refine ⟨p, ρ, fun t => ω (c (τ t)), hpΔ, hπp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- type marginal
    ext F hF
    rw [Measure.map_apply measurable_fst hF, hρapply _ (measurable_fst hF)]
    have hpre : ∀ n l, g n l ⁻¹' (Prod.fst ⁻¹' F) = F := fun n l => rfl
    simp only [hpre]
    simp only [← Finset.sum_mul, hwsum, one_mul]
    rw [hpart F hF]
    rw [Finset.sum_coe_sort S (fun n => ν (F ∩ A n))]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnS => ?_
    exact measure_mono_null inter_subset_right (hzero n hn hnS)
  · -- concentration
    intro F hF hFsub
    rw [hρapply _ hF.compl]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun l _ => ?_
    have : g n l ⁻¹' Fᶜ ∩ A n.1 = ∅ := by
      ext t
      simp only [mem_inter_iff, Set.mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hnot ht
      have hτt : τ t = n.1 := ht
      exact hnot (hFsub t (c n.1) (z n l) (by rw [← hτt]; exact hτd t) (hz n l))
    rw [this, measure_empty, mul_zero]
  · -- the approximate endowment map is measurable
    exact (measurable_from_nat (f := fun n => ω (c n))).comp hτ
  · exact fun t => ⟨c (τ t), hτd t, rfl⟩
  · -- integrability of each coordinate
    intro i
    have hfc : Continuous fun z : K × (ι → ℝ) => z.2 i := (continuous_apply i).comp continuous_snd
    rw [hρdef, integrable_finsetSum_measure]
    intro n _
    rw [integrable_finsetSum_measure]
    intro l _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_map_measure hfc.aestronglyMeasurable (hg n l).aemeasurable).2
      (integrable_const _)
  · -- mean bundle
    intro i
    have hfc : Continuous fun z : K × (ι → ℝ) => z.2 i := (continuous_apply i).comp continuous_snd
    have hint : ∀ n l, Integrable (fun z : K × (ι → ℝ) => z.2 i) ((ν.restrict (A n.1)).map (g n l)) :=
      fun n l => (integrable_map_measure hfc.aestronglyMeasurable (hg n l).aemeasurable).2
        (integrable_const _)
    have hL : ∫ z, z.2 i ∂ρ = ∑ n : S, m n.1 * xbar n i := by
      rw [hρdef, integral_finsetSum_measure fun n _ => (integrable_finsetSum_measure).2
        fun l _ => (hint n l).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_finsetSum_measure fun l _ => (hint n l).smul_measure ENNReal.ofReal_ne_top]
      have hxi : xbar n i = ∑ l, w n l * z n l i := by
        rw [← hwz n]; simp [Finset.sum_apply]
      rw [hxi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_smul_measure, integral_map (hg n l).aemeasurable hfc.aestronglyMeasurable,
        ENNReal.toReal_ofReal (hw0 n l)]
      simp only [hgdef, integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      simp only [hmdef, Measure.real]
      ring
    have hR : ∫ t, ω (c (τ t)) i ∂ν = ∑ n : S, m n.1 * ω (c n.1) i := by
      have hfun : (fun t => ω (c (τ t)) i) =
          fun t => ∑ n ∈ range N, (A n).indicator (fun _ => ω (c n) i) t := by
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
    have := congrFun hclear i
    simpa [Finset.sum_apply] using this

open MeasureTheory in
/-- **Existence of an equilibrium distribution with infinitely many types**
(Hildenbrand 1974, ch. 2; Hart, Hildenbrand and Kohlberg 1974; the
distributional form of Aumann 1966). Agents' characteristics `t` lie in a compact
metric space `K` and are distributed according to an arbitrary probability
measure `ν`, which may have infinite (e.g. continuous) support. Type `t` has
utility `U t`, jointly continuous in `(t, x)` and strongly monotone, but **not**
assumed quasiconcave, and endowment `ω t ≫ 0`, continuous in `t`. Then there
are prices `p ≫ 0` and a probability distribution `ρ` of types and bundles
such that
* the type marginal of `ρ` is `ν`,
* `ρ`-almost every pair `(t, x)` has `x` in type `t`'s demand at `p`,
* the mean bundle equals the mean endowment: `∫ x dρ = ∫ ω dν`.

Proof: approximate by finitely many cells of shrinking diameter
(`exists_stage`); prices stay in a compact subset of the open simplex by the
uniform boundary lemma (`eventually_lt_sum_of_mem_demand`), and all mass stays
in a compact box; pass to a convergent subsequence (Prokhorov compactness),
keep the support condition by the portmanteau theorem and the closed demand
graph (`isClosed_demand_graph`), and the mean by weak convergence. -/
theorem exists_equilibriumDistribution [Nonempty ι] [DecidableEq ι] {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t, PositivePrices (ω t))
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ∃ (p : ι → ℝ) (ρ : Measure (K × (ι → ℝ))), PositivePrices p ∧ IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1))) ∧
      Integrable (fun z : K × (ι → ℝ) => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, ω t ∂ν := by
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
  -- uniform price floor
  set UB : Set (ι → ℝ) := {q | ∀ t d, d ∈ demand (prefOf (U t)) q (cost q (ω t)) → B < ∑ j, d j}
    with hUB
  obtain ⟨π, hπ0, hπ⟩ := AumannExistence.exists_pos_le_of_notMem (U := UB) fun p hp i hpi =>
    eventually_lt_sum_of_mem_demand hU hmono hω hωpos hp hpi B
  have hπ' : ∀ q ∈ priceSimplex ι, (∃ t d, d ∈ demand (prefOf (U t)) q (cost q (ω t)) ∧
      ∑ j, d j ≤ B) → ∀ i, π ≤ q i := fun q hq ⟨t, d, hd, hle⟩ =>
    hπ q hq fun h => absurd (h t d hd) (not_lt.2 hle)
  -- demanded bundles at prices above the floor lie in a box
  set R : ℝ := B / π with hRdef
  have hbox : ∀ q ∈ priceSimplex ι, (∀ i, π ≤ q i) → ∀ t d,
      d ∈ demand (prefOf (U t)) q (cost q (ω t)) → d ∈ Icc (0 : ι → ℝ) (fun _ => R) := by
    intro q hq hqπ t d hd
    refine ⟨hd.1.1, fun j => ?_⟩
    have h1 : q j * d j ≤ cost q d :=
      Finset.single_le_sum (f := fun k => q k * d k)
        (fun k _ => mul_nonneg (hq.1 k) (hd.1.1 k)) (mem_univ j)
    have h2 : cost q (ω t) ≤ ∑ i, ω t i :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hωpos t i).le
        (le_one_of_mem_priceSimplex hq i)
    have h3 : π * d j ≤ q j * d j := mul_le_mul_of_nonneg_right (hqπ j) (hd.1.1 j)
    show d j ≤ B / π
    rw [le_div_iff₀ hπ0]
    linarith [hd.1.2, hB t]
  -- the approximation stages
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  choose P ρ ω' hPΔ hPπ hmarg hconc hω'm hω'd hint hmean using fun k : ℕ =>
    exists_stage (K := K) hU hmono hωpos ν hB hπ' (hεpos k)
  set Kbox : Set (K × (ι → ℝ)) := univ ×ˢ Icc (0 : ι → ℝ) (fun _ => R) with hKbox
  have hKboxc : IsCompact Kbox := isCompact_univ.prod isCompact_Icc
  have hboxk : ∀ k, ρ k Kboxᶜ = 0 := fun k =>
    hconc k Kbox hKboxc.isClosed.measurableSet fun t t' x _ hx =>
      ⟨mem_univ t, hbox (P k) (hPΔ k) (hPπ k) t' x hx⟩
  have hprob : ∀ k, IsProbabilityMeasure (ρ k) := fun k => by
    constructor
    have := congrArg (fun μ : Measure K => μ univ) (hmarg k)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] at this
    exact this
  set ρP : ℕ → ProbabilityMeasure (K × (ι → ℝ)) := fun k => ⟨ρ k, hprob k⟩ with hρP
  set Cρ : Set (ProbabilityMeasure (K × (ι → ℝ))) := {μ | ∀ _n : ℕ, μ Kboxᶜ ≤ (0 : NNReal)}
    with hCρ
  have hCρc : IsCompact Cρ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ => 0)
      (K := fun _ => Kbox) tendsto_const_nhds (fun _ => hKboxc) (Or.inr monotone_const)
  have hρPC : ∀ k, ρP k ∈ Cρ := fun k _ => by
    simp [hρP, hboxk k]
  obtain ⟨⟨p, ρl⟩, ⟨hpΔ, hρC⟩, φ, hφ, hlim⟩ :=
    (isCompact_priceSimplex.prod hCρc).tendsto_subseq (x := fun k => (P k, ρP k))
      fun k => ⟨hPΔ k, hρPC k⟩
  have hP : Tendsto (fun k => P (φ k)) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hlim
  have hρ : Tendsto (fun k => ρP (φ k)) atTop (𝓝 ρl) := (continuous_snd.tendsto _).comp hlim
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hpπ : ∀ i, π ≤ p i := fun i =>
    ge_of_tendsto (((continuous_apply i).tendsto p).comp hP)
      (Eventually.of_forall fun k => hPπ (φ k) i)
  have hpos : PositivePrices p := fun i => lt_of_lt_of_le hπ0 (hpπ i)
  have hρlbox : (ρl : Measure (K × (ι → ℝ))) Kboxᶜ = 0 :=
    (ProbabilityMeasure.null_iff_toMeasure_null ρl _).1 (nonpos_iff_eq_zero.1 (hρC 0))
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
  -- the mean
  have hR0 : 0 ≤ R := div_nonneg ((Finset.sum_nonneg fun i _ => (hωpos t₁ i).le)) hπ0.le
  have hcoord : ∀ i, (∀ k, Integrable (fun t => ω' k t i) ν) ∧ Integrable (fun t => ω t i) ν ∧
      Tendsto (fun k => ∫ t, ω' k t i ∂ν) atTop (𝓝 (∫ t, ω t i ∂ν)) := by
    intro i
    have hωi : ∀ t, |ω t i| ≤ B := fun t => by
      rw [abs_of_pos (hωpos t i)]
      exact (Finset.single_le_sum (fun j _ => (hωpos t j).le) (mem_univ i)).trans (hB t)
    have hω'i : ∀ k t, |ω' k t i| ≤ B := fun k t => by
      obtain ⟨t', -, h⟩ := hω'd k t
      rw [h]; exact hωi t'
    have hint1 : ∀ k, Integrable (fun t => ω' k t i) ν := fun k =>
      Integrable.of_bound (((measurable_pi_apply i).comp (hω'm k)).aestronglyMeasurable) B
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hω'i k t)
    have hint2 : Integrable (fun t => ω t i) ν :=
      Integrable.of_bound (((continuous_apply i).comp hω).aestronglyMeasurable) B
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hωi t)
    refine ⟨hint1, hint2, ?_⟩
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
    rw [Real.dist_eq, ← integral_sub (hint1 k) hint2]
    have := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hbound)
    rw [show ν.real univ = 1 by simp, mul_one, Real.norm_eq_abs] at this
    linarith
  have hfi : ∀ i, ∃ f : BoundedContinuousFunction (K × (ι → ℝ)) ℝ, ∀ z ∈ Kbox, f z = z.2 i := by
    intro i
    refine ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun z : K × (ι → ℝ) => max 0 (min R (z.2 i)), by fun_prop⟩ R fun x y => ?_,
      fun z hz => ?_⟩
    · simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor
      · have h1 : 0 ≤ max 0 (min R (y.2 i)) := le_max_left _ _
        have h2 : max 0 (min R (x.2 i)) ≤ R := max_le hR0 (min_le_left _ _)
        linarith [le_max_left 0 (min R (x.2 i)), min_le_left R (y.2 i),
          max_le hR0 (min_le_left R (y.2 i))]
      · have h2 : max 0 (min R (x.2 i)) ≤ R := max_le hR0 (min_le_left _ _)
        linarith [le_max_left 0 (min R (y.2 i))]
    · simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      have h0 : (0 : ℝ) ≤ z.2 i := hz.2.1 i
      have h1 : z.2 i ≤ R := hz.2.2 i
      rw [min_eq_right h1, max_eq_right h0]
  choose f hf using hfi
  have haebox : ∀ μ : Measure (K × (ι → ℝ)), μ Kboxᶜ = 0 → ∀ᵐ z ∂μ, z ∈ Kbox := fun μ h => by
    exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun z hz => not_not.1 hz
  have hmeanl : ∀ i, Integrable (fun z : K × (ι → ℝ) => z.2 i) (ρl : Measure (K × (ι → ℝ))) ∧
      ∫ z, z.2 i ∂(ρl : Measure (K × (ι → ℝ))) = ∫ t, ω t i ∂ν := by
    intro i
    have hcongr : ∀ μ : Measure (K × (ι → ℝ)), μ Kboxᶜ = 0 →
        (fun z : K × (ι → ℝ) => f i z) =ᵐ[μ] fun z => z.2 i := fun μ h => by
      filter_upwards [haebox μ h] with z hz using hf i z hz
    refine ⟨((f i).integrable (ρl : Measure (K × (ι → ℝ)))).congr (hcongr _ hρlbox), ?_⟩
    rw [← integral_congr_ae (hcongr _ hρlbox)]
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) (f i)
    have h2 : Tendsto (fun k => ∫ z, f i z ∂(ρP (φ k) : Measure (K × (ι → ℝ)))) atTop
        (𝓝 (∫ t, ω t i ∂ν)) := by
      refine ((hcoord i).2.2.comp hφtop).congr fun k => ?_
      simp only [Function.comp_apply]
      rw [← hmean (φ k) i]
      exact (integral_congr_ae (hcongr _ (hboxk (φ k)))).symm
    exact tendsto_nhds_unique h1 h2
  -- the support: almost every pair is a demand pair at the limit prices
  set Pset : Set (ι → ℝ) := priceSimplex ι ∩ {q | (fun _ => π) ≤ q} with hPset
  have hPsetc : IsClosed Pset :=
    isCompact_priceSimplex.isClosed.inter (isClosed_le continuous_const continuous_id)
  have hPsetpos : ∀ q ∈ Pset, PositivePrices q := fun q hq i => lt_of_lt_of_le hπ0 (hq.2 i)
  have hD := isClosed_demand_graph hU hω hωpos hPsetc hPsetpos
  set G : ℝ → Set (K × (ι → ℝ)) := fun δ => {z | ∃ q ∈ Pset ∩ Metric.closedBall p δ, ∃ t',
    dist z.1 t' ≤ δ ∧ z.2 ∈ demand (prefOf (U t')) q (cost q (ω t'))} with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Q := Pset ∩ Metric.closedBall p δ with hQ
    have hQc : IsCompact Q := isCompact_priceSimplex.inter_right
      (isClosed_le continuous_const continuous_id) |>.inter_right Metric.isClosed_closedBall
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    set H : Set ((Q × K) × (K × (ι → ℝ))) := {w | dist w.2.1 w.1.2 ≤ δ ∧
      ((w.1.1 : ι → ℝ), w.1.2, w.2.2) ∈ {z : (ι → ℝ) × K × (ι → ℝ) |
        z.1 ∈ Pset ∧ z.2.2 ∈ demand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))}} with hH
    have hHc : IsClosed H := by
      have c1 : Continuous fun w : (Q × K) × (K × (ι → ℝ)) => dist w.2.1 w.1.2 :=
        (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_fst)
      have c2 : Continuous fun w : (Q × K) × (K × (ι → ℝ)) =>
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
      refine ⟨P (φ k), ⟨⟨hPΔ (φ k), fun i => hPπ (φ k) i⟩, hk⟩, t', ?_, hx⟩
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
  have hae : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))),
      z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1)) := by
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
  refine ⟨p, ρl, hpos, inferInstance, hmargl, hae,
    integrable_pi_iff.2 fun i => (hmeanl i).1, ?_⟩
  funext i
  rw [eval_integral (fun i => (hmeanl i).1), eval_integral (fun i => (hcoord i).2.1)]
  exact (hmeanl i).2

/-! ### Witness: a continuum of distinct non-convex types -/

open Continuum.ContinuumEconomy in
/-- Tilted square utility of type `t ∈ [0,1]`: `x₀² + x₁² + t x₀`. -/
def uTilt (t : unitInterval) (x : Fin 2 → ℝ) : ℝ := uSq x + (t : ℝ) * x 0

open Continuum.ContinuumEconomy in
theorem continuous_uTilt : Continuous (Function.uncurry uTilt) := by
  unfold uTilt uSq Function.uncurry
  fun_prop

open Continuum.ContinuumEconomy in
theorem stronglyMonotone_uTilt (t : unitInterval) : StronglyMonotone (prefOf (uTilt t)) := by
  intro x y hx hxy hne
  obtain ⟨h1, h2⟩ := stronglyMonotone_uSq x y hx hxy hne
  have hlt : uSq x < uSq y := lt_of_le_of_ne h1 fun h => h2 (le_of_eq h.symm)
  have ht : (t : ℝ) * x 0 ≤ t * y 0 := mul_le_mul_of_nonneg_left (hxy 0) t.2.1
  have : uTilt t x < uTilt t y := by unfold uTilt; linarith
  exact ⟨this.le, not_le.2 this⟩

open Continuum.ContinuumEconomy in
/-- Every type's preferences are **non-convex**. -/
theorem not_quasiconcaveOn_uTilt (t : unitInterval) : ¬ QuasiconcaveOn ℝ (Ici 0) (uTilt t) := by
  intro h
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h3 := h (uTilt t ![0, 2]) (x := ![2, 0]) (y := ![0, 2])
    ⟨fun i => by fin_cases i <;> simp, by simp [uTilt, uSq]; nlinarith [t.2.1]⟩
    ⟨fun i => by fin_cases i <;> simp, le_rfl⟩ (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simp [uTilt, uSq] at h3
  norm_num at h3
  linarith

/-- The types are **pairwise distinct**: different types have different
preferences (not merely different utility representations). -/
theorem prefOf_uTilt_injective : Function.Injective fun t => prefOf (uTilt t) := by
  have key : ∀ t t' : unitInterval, (t : ℝ) < t' → prefOf (uTilt t) ≠ prefOf (uTilt t') := by
    intro t t' hlt h
    set m : ℝ := 1 + ((t : ℝ) + t') / 2
    have hm : 0 ≤ m := by have := t.2.1; have := t'.2.1; positivity
    have h2 := congrFun (congrFun h ![1, 0]) ![0, Real.sqrt m]
    simp only [prefOf, uTilt, Continuum.ContinuumEconomy.uSq] at h2
    simp [Real.sq_sqrt hm] at h2
    have : (1 : ℝ) + t' ≥ m := by simp only [m]; linarith
    have := h2.2 (by linarith)
    simp only [m] at this
    linarith
  intro t t' h
  rcases lt_trichotomy (t : ℝ) t' with hlt | heq | hgt
  · exact absurd h (key t t' hlt)
  · exact Subtype.ext heq
  · exact absurd h.symm (key t' t hgt)

open Continuum.ContinuumEconomy MeasureTheory in
/-- **Witness.** A continuum of pairwise distinct, non-convex types `t ∈ [0,1]`,
distributed uniformly, each endowed with `(1,1)`: an equilibrium distribution
exists. -/
theorem uTilt_exists_equilibriumDistribution :
    ∃ (p : Fin 2 → ℝ) (ρ : Measure (unitInterval × (Fin 2 → ℝ))), PositivePrices p ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = (volume : Measure unitInterval) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (uTilt z.1)) p (cost p one2)) ∧
      Integrable (fun z : unitInterval × (Fin 2 → ℝ) => z.2) ρ ∧ ∫ z, z.2 ∂ρ = one2 := by
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ := exists_equilibriumDistribution continuous_uTilt
    stronglyMonotone_uTilt (ω := fun _ => one2) continuous_const
    (fun _ _ => by simp [one2]) volume
  refine ⟨p, ρ, hp, hρ, hm, hd, hi, ?_⟩
  rw [he, integral_const]
  simp

end DistExistence

end Econ
