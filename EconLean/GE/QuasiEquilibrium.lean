/-
# Quasi-equilibrium with possibly zero prices (Hildenbrand 1974, §2.2)

The existence theorems so far produce prices `p ≫ 0`. For merely monotone
preferences (Leontief, linear) an equilibrium may need zero prices: with
Leontief traders and an excess supply of one good, that good must be free. This
file drops the free-good hypothesis.

## Main results

* `quasiDemand`: affordable bundles such that every strictly better bundle costs
  at least the wealth (Debreu's quasi-equilibrium condition);
  `isClosed_quasiDemand_graph` (no positivity of prices needed),
  `cost_eq_of_mem_quasiDemand` (Walras' law for monotone preferences),
  `mem_demand_of_mem_quasiDemand` (quasi-demand is demand at positive wealth).
* `exists_quasiEquilibriumDistribution`: for a compact metric family of jointly
  continuous monotone utilities and integrable endowments with `∫ e ≫ 0`, there
  are prices `p` in the simplex and a distribution `ρ` with first marginal `ν`
  such that almost every bundle is in the quasi-demand and costs exactly the
  endowment, `∫ x ≤ ∫ e`, and every good in excess supply is free (free
  disposal).
* `exists_freeDisposalEquilibriumDistribution`: if moreover `e ≫ 0` a.e., the
  quasi-demand is the demand.
* Witness: Leontief traders `min(x₀, x₁)` owning `(1, 2)`: an equilibrium with
  free disposal exists (`leontief_exists`), but none with `p ≫ 0` and exact
  clearing (`leontief_no_positive_equilibrium`), and the free-good property
  fails (`not_freeGoodImproves_leontief`).

## Scope

Distribution level (Hildenbrand's §2.2 statement for distributions); the
allocation-level (Aumann-style) theorems are derived in `GE.QuasiAllocation`.
Preferences come from a compact metric family of jointly continuous monotone
utilities, a restriction relative to Hildenbrand's arbitrary distributions on
monotone preferences. For equilibrium (not quasi-equilibrium) only positive
wealth `p · e > 0` a.e. is used; `e ≫ 0` a.s. is the standard sufficient
condition stated here.

## Proof

Perturb to `U + s Σ x` (strongly monotone), take equilibrium distributions of
the truncated perturbed economies with prices in the simplex, and pass to the
limit `s → 0` along a Prokhorov subsequence. The quasi-demand graph is closed
for all prices in the simplex, so it survives the limit even when some prices
vanish; Fatou gives `∫ x ≤ ∫ e`.
-/
module

public import EconLean.GE.IntegrableEndowment

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset MeasureTheory

variable {ι : Type*}

/-- **Quasi-demand**: affordable bundles such that any strictly better bundle
`y ≥ 0` costs at least the wealth. -/
def quasiDemand [Fintype ι] (R : (ι → ℝ) → (ι → ℝ) → Prop) (p : ι → ℝ) (w : ℝ) :
    Set (ι → ℝ) :=
  {x | x ∈ budgetSet p w ∧ ∀ y, 0 ≤ y → P R y x → w ≤ cost p y}

theorem demand_subset_quasiDemand [Fintype ι] (R : (ι → ℝ) → (ι → ℝ) → Prop) (p : ι → ℝ)
    (w : ℝ) : demand R p w ⊆ quasiDemand R p w :=
  fun _ hx => ⟨hx.1, fun y hy hP => not_lt.1 fun hlt => hP.2 (hx.2 y ⟨hy, hlt.le⟩)⟩

theorem continuous_cost [Fintype ι] :
    Continuous fun z : (ι → ℝ) × (ι → ℝ) => cost z.1 z.2 := by
  simp only [cost]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- **The quasi-demand graph is closed**, for all prices (no positivity). -/
theorem isClosed_quasiDemand_graph [Fintype ι] {K : Type*} [TopologicalSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U)) {ω : K → ι → ℝ}
    (hω : Continuous ω) :
    IsClosed {z : (ι → ℝ) × K × (ι → ℝ) |
      z.2.2 ∈ quasiDemand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))} := by
  have hq : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.1 := continuous_fst
  have ht : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.2.1 := continuous_fst.comp continuous_snd
  have hx : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => z.2.2 := continuous_snd.comp continuous_snd
  have hw : Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => cost z.1 (ω z.2.1) :=
    continuous_cost.comp (hq.prodMk (hω.comp ht))
  have hUc : ∀ {f : (ι → ℝ) × K × (ι → ℝ) → ι → ℝ}, Continuous f →
      Continuous fun z : (ι → ℝ) × K × (ι → ℝ) => U z.2.1 (f z) := fun hf =>
    hU.comp (ht.prodMk hf)
  have : {z : (ι → ℝ) × K × (ι → ℝ) |
      z.2.2 ∈ quasiDemand (prefOf (U z.2.1)) z.1 (cost z.1 (ω z.2.1))} =
      {z | 0 ≤ z.2.2} ∩ {z | cost z.1 z.2.2 ≤ cost z.1 (ω z.2.1)} ∩
        ⋂ y : ι → ℝ, {z | 0 ≤ y → U z.2.1 y ≤ U z.2.1 z.2.2 ∨
          cost z.1 (ω z.2.1) ≤ cost z.1 y} := by
    ext z
    simp only [quasiDemand, budgetSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, P, prefOf]
    refine ⟨fun ⟨⟨h0, hc⟩, h⟩ => ⟨⟨h0, hc⟩, fun y hy => ?_⟩,
      fun ⟨⟨h0, hc⟩, h⟩ => ⟨⟨h0, hc⟩, fun y hy hP => ?_⟩⟩
    · by_cases hle : U z.2.1 y ≤ U z.2.1 z.2.2
      · exact Or.inl hle
      · exact Or.inr (h y hy ⟨(not_le.1 hle).le, hle⟩)
    · exact (h y hy).resolve_left hP.2
  rw [this]
  refine ((isClosed_le continuous_const hx).inter
    (isClosed_le (continuous_cost.comp (hq.prodMk hx)) hw)).inter
    (isClosed_iInter fun y => ?_)
  by_cases hy : 0 ≤ y
  · have : {z : (ι → ℝ) × K × (ι → ℝ) | 0 ≤ y → U z.2.1 y ≤ U z.2.1 z.2.2 ∨
        cost z.1 (ω z.2.1) ≤ cost z.1 y} =
        {z | U z.2.1 y ≤ U z.2.1 z.2.2} ∪ {z | cost z.1 (ω z.2.1) ≤ cost z.1 y} := by
      ext z; simp [hy]
    rw [this]
    exact (isClosed_le (hUc continuous_const) (hUc hx)).union
      (isClosed_le hw (continuous_cost.comp (hq.prodMk continuous_const)))
  · have : {z : (ι → ℝ) × K × (ι → ℝ) | 0 ≤ y → U z.2.1 y ≤ U z.2.1 z.2.2 ∨
        cost z.1 (ω z.2.1) ≤ cost z.1 y} = univ := by
      ext z; simp [hy]
    rw [this]; exact isClosed_univ

/-- **Walras' law for quasi-demand** under monotonicity: the bundle costs
exactly the wealth. -/
theorem cost_eq_of_mem_quasiDemand [Fintype ι] {R : (ι → ℝ) → (ι → ℝ) → Prop}
    (hm : MonotonePref R) {p : ι → ℝ} {w : ℝ} {x : ι → ℝ} (hx : x ∈ quasiDemand R p w) :
    cost p x = w := by
  refine le_antisymm hx.1.2 (le_of_forall_pos_lt_add fun ε hε => ?_)
  set S : ℝ := ∑ i, |p i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  set δ : ℝ := ε / (2 * (S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hy0 : 0 ≤ x + fun _ => δ := fun i => add_nonneg (hx.1.1 i) hδ0.le
  have hP : P R (x + fun _ => δ) x := hm x _ hx.1.1 fun i => by simp [hδ0]
  have h1 := hx.2 _ hy0 hP
  have h2e : cost p (x + fun _ => δ) = cost p x + ∑ i, p i * δ := by
    simp [cost, mul_add, Finset.sum_add_distrib]
  have h2' : ∑ i, p i * δ ≤ δ * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hδ0.le
  have h2 : cost p (x + fun _ => δ) ≤ cost p x + δ * S := by rw [h2e]; linarith
  have h3 : δ * S < ε := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Quasi-demand is demand at positive wealth** (continuous utility,
nonnegative prices). -/
theorem mem_demand_of_mem_quasiDemand [Fintype ι] {u : (ι → ℝ) → ℝ} (hu : Continuous u)
    {p : ι → ℝ} (hp : 0 ≤ p) {w : ℝ} (hw : 0 < w) {x : ι → ℝ}
    (hx : x ∈ quasiDemand (prefOf u) p w) : x ∈ demand (prefOf u) p w := by
  refine ⟨hx.1, fun y hy => ?_⟩
  by_contra hlt
  simp only [prefOf, not_le] at hlt
  have hcy0 : 0 ≤ cost p y := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hy.1 i)
  -- shrink `y` slightly: still better, now strictly cheaper than `w`
  have hcont : Tendsto (fun s : ℝ => u (s • y)) (𝓝 1) (𝓝 (u y)) := by
    have : Continuous fun s : ℝ => u (s • y) := hu.comp (continuous_id.smul continuous_const)
    simpa using this.tendsto 1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hlt))
  set s : ℝ := max (1 / 2) (1 - ε / 2) with hsdef
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs : s < 1 := max_lt (by norm_num) (by linarith)
  have hs1 : u x < u (s • y) := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right (1 / 2 : ℝ) (1 - ε / 2); linarith
    · linarith)
  have hsy0 : 0 ≤ s • y := fun i => mul_nonneg hs0.le (hy.1 i)
  have hcs : cost p (s • y) = s * cost p y := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := hx.2 _ hsy0 ⟨hs1.le, not_le.2 hs1⟩
  rw [hcs] at h1
  have : s * cost p y < w := by
    rcases eq_or_lt_of_le hcy0 with h | h
    · rw [← h, mul_zero]; exact hw
    · calc s * cost p y < 1 * cost p y := mul_lt_mul_of_pos_right hs h
        _ = cost p y := one_mul _
        _ ≤ w := hy.2
  linarith

theorem exists_quasiEquilibriumDistribution [Fintype ι] [Nonempty ι]
    [DecidableEq ι]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, MonotonePref (prefOf (U t)))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2)
    (hint : Integrable (fun t => t.2) ν) (hagg : ∀ i, 0 < ∫ t, t.2 i ∂ν) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), p ∈ priceSimplex ι ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ quasiDemand (prefOf (U z.1.1)) p (cost p z.1.2)) ∧
      (∀ᵐ z ∂ρ, cost p z.2 = cost p z.1.2) ∧ Integrable (fun z => z.2) ρ ∧
      (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, t.2 i ∂ν) ∧
      ∀ i, p i * (∫ t, t.2 i ∂ν - ∫ z, z.2 i ∂ρ) = 0 := by
  classical
  have hei : ∀ i, Integrable (fun t : K × (ι → ℝ) => t.2 i) ν := fun i => hint.eval i
  set E : ι → ℝ := fun i => ∫ t, t.2 i ∂ν with hEdef
  set Mt : ℝ := ∑ i, E i with hMtdef
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => (hagg i).le
  have hcc : ∀ (M : ℝ) i, Continuous fun t : K × (ι → ℝ) => clampEndow M t.2 i := fun M i =>
    (continuous_apply i).comp ((continuous_clampEndow M).comp continuous_snd)
  have hci : ∀ (M : ℝ) i, 0 ≤ M → Integrable (fun t : K × (ι → ℝ) => clampEndow M t.2 i) ν :=
    fun M i hM => Integrable.of_bound (hcc M i).aestronglyMeasurable M
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_le]
        have h := clampEndow_mem_Icc hM t.2
        have h0 : (0 : ℝ) ≤ clampEndow M t.2 i := h.1 i
        exact ⟨by linarith, h.2 i⟩)
  have hcle : ∀ (M : ℝ) i, 0 ≤ M → ∫ t, clampEndow M t.2 i ∂ν ≤ E i := fun M i hM =>
    integral_mono_ae (hci M i hM) (hei i) (hν0.mono fun t ht =>
      (clampEndow_le_posEndow M t.2 i).trans (by rw [posEndow_of_nonneg ht]))
  have hc1 : ∀ i, 0 < ∫ t, clampEndow 1 t.2 i ∂ν := by
    intro i
    rw [integral_pos_iff_support_of_nonneg
      (fun t : K × (ι → ℝ) => (clampEndow_mem_Icc zero_le_one t.2).1 i)
      (hci 1 i zero_le_one)]
    have h := (integral_pos_iff_support_of_nonneg_ae (hν0.mono fun t ht => ht i) (hei i)).1
      (hagg i)
    refine h.trans_le (measure_mono_ae (hν0.mono fun t ht hs => ?_))
    have hs' : t.2 i ≠ 0 := hs
    have hpos : 0 < t.2 i := lt_of_le_of_ne (ht i) hs'.symm
    show clampEndow 1 t.2 i ≠ 0
    simp only [clampEndow]
    exact (lt_max_of_lt_right (lt_min one_pos hpos)).ne'
  have hlev : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) + 1 := fun k => by positivity
  have haggk : ∀ (k : ℕ) i, 0 < ∫ t, clampEndow ((k : ℝ) + 1) t.2 i ∂ν := fun k i =>
    lt_of_lt_of_le (hc1 i) (integral_mono (hci 1 i zero_le_one) (hci _ i (hlev k))
      fun t => clampEndow_mono (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) t.2 i)
  -- perturbed utilities `Wp (t, s) = U t + s · Σ x`
  set Wp : K × ℝ → (ι → ℝ) → ℝ := fun z x => U z.1 x + z.2 * ∑ j, x j with hWpdef
  have hWpc : Continuous (Function.uncurry Wp) := by
    have h1 : Continuous fun w : (K × ℝ) × (ι → ℝ) => U w.1.1 w.2 :=
      hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun w : (K × ℝ) × (ι → ℝ) => w.1.2 * ∑ j, w.2 j :=
      (continuous_snd.comp continuous_fst).mul
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd)
    exact h1.add h2
  have hWp0 : ∀ t, Wp (t, 0) = U t := fun t => by funext x; simp [hWpdef]
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  have hWpt : ∀ z, Continuous (Wp z) := fun z => hWpc.comp (Continuous.prodMk_right z)
  set sk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hskdef
  have hsk0 : ∀ k, 0 < sk k := fun k => by simp only [hskdef]; positivity
  have hsk1 : ∀ k, sk k ≤ 1 := fun k => by
    simp only [hskdef]
    rw [div_le_one (by positivity)]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hUkc : ∀ k, Continuous (Function.uncurry fun t => Wp (t, sk k)) := fun k =>
    hWpc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hUkm : ∀ k t, StronglyMonotone (prefOf (Wp (t, sk k))) := fun k t =>
    stronglyMonotone_pert (hUt t) (hmono t) (hsk0 k)
  choose P ρ hPΔ hPpos hprob hmarg hdem hint' hmean using fun k : ℕ =>
    exists_truncStage (hUkc k) (hUkm k) ν (hlev k) (haggk k)
  have hmeanj : ∀ k j, ∫ z, z.2 j ∂(ρ k) = ∫ t, clampEndow ((k : ℝ) + 1) t.2 j ∂ν := by
    intro k j
    rw [← eval_integral (fun i => (hint' k).eval i), hmean k,
      eval_integral (fun i => hci _ i (hlev k))]
  have hx0 : ∀ k, ∀ᵐ z ∂(ρ k), 0 ≤ z.2 := fun k => (hdem k).mono fun z hz => hz.1.1
  have hsumle : ∀ k, ∫ z, ∑ j, z.2 j ∂(ρ k) ≤ Mt := by
    intro k
    rw [integral_finsetSum _ fun j _ => (hint' k).eval j]
    exact Finset.sum_le_sum fun j _ => by rw [hmeanj]; exact hcle _ j (hlev k)
  -- integrals of functions of the characteristic under a stage
  have hfst : ∀ k (F : K × (ι → ℝ) → ℝ), Continuous F →
      ∫ z, F z.1 ∂(ρ k) = ∫ t, F (truncType ((k : ℝ) + 1) t) ∂ν := by
    intro k F hF
    have h1 := integral_map (μ := ρ k) measurable_fst.aemeasurable (f := F)
      hF.aestronglyMeasurable
    have h2 := integral_map (μ := ν) (continuous_truncType ((k : ℝ) + 1)).measurable.aemeasurable
      (f := F) hF.aestronglyMeasurable
    rw [← h1, hmarg k, h2]
  -- a convergent subsequence of prices
  obtain ⟨p, hpΔ, φ, hφ, hP⟩ := isCompact_priceSimplex.tendsto_subseq hPΔ
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- every coordinate is bounded by the sum of absolute values
  have habs : ∀ (v : ι → ℝ) j, |v j| ≤ ∑ m, |v m| := fun v j =>
    Finset.single_le_sum (f := fun m => |v m|) (fun m _ => abs_nonneg _) (mem_univ j)
  set φ' : ℕ → ℕ := φ with hφ'def
  have hφ' : StrictMono φ' := hφ
  have hP' : Tendsto (fun k => P (φ' k)) atTop (𝓝 p) := hP
  -- tightness: Markov's inequality on the size of characteristics and bundles
  set V : (K × (ι → ℝ)) × (ι → ℝ) → ℝ := fun z => ∑ j, |z.1.2 j| + ∑ j, |z.2 j| with hVdef
  have hVc : Continuous V := by simp only [hVdef]; fun_prop
  have hV0 : ∀ z, 0 ≤ V z := fun z => add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hVint : ∀ k, Integrable V (ρ k) ∧ ∫ z, V z ∂(ρ k) ≤ 2 * Mt := by
    intro k
    have hF : Continuous fun t : K × (ι → ℝ) => ∑ j, |t.2 j| := by fun_prop
    have hI1 : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => ∑ j, |z.1.2 j|) (ρ k) := by
      have : Integrable (fun t : K × (ι → ℝ) => ∑ j, |t.2 j|) ((ρ k).map Prod.fst) := by
        rw [hmarg k, integrable_map_measure hF.aestronglyMeasurable
          (continuous_truncType _).measurable.aemeasurable]
        exact integrable_finsetSum _ fun j _ => ((hci _ j (hlev k)).abs)
      exact this.comp_measurable measurable_fst
    have hI2 : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => ∑ j, |z.2 j|) (ρ k) :=
      integrable_finsetSum _ fun j _ => ((hint' k).eval j).abs
    refine ⟨hI1.add hI2, ?_⟩
    rw [hVdef, integral_add hI1 hI2, hfst k _ hF]
    have h1 : ∫ t, ∑ j, |(truncType ((k : ℝ) + 1) t).2 j| ∂ν ≤ Mt := by
      show ∫ t, ∑ j, |clampEndow ((k : ℝ) + 1) t.2 j| ∂ν ≤ Mt
      have : (fun t : K × (ι → ℝ) => ∑ j, |clampEndow ((k : ℝ) + 1) t.2 j|) =
          fun t => ∑ j, clampEndow ((k : ℝ) + 1) t.2 j := funext fun t =>
        Finset.sum_congr rfl fun j _ => abs_of_nonneg ((clampEndow_mem_Icc (hlev k) t.2).1 j)
      rw [this, integral_finsetSum _ fun j _ => hci _ j (hlev k)]
      exact Finset.sum_le_sum fun j _ => hcle _ j (hlev k)
    have h2 : ∫ z, ∑ j, |z.2 j| ∂(ρ k) ≤ Mt := by
      rw [integral_congr_ae ((hx0 k).mono fun z hz => show ∑ j, |z.2 j| = ∑ j, z.2 j from
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (hz j))]
      exact hsumle k
    linarith
  set Rn : ℕ → ℝ := fun n => (2 * Mt + 1) * ((n : ℝ) + 1) with hRn
  set Cn : ℕ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun n => {z | V z ≤ Rn n} with hCn
  have hCnc : ∀ n, IsCompact (Cn n) := by
    intro n
    refine ((isCompact_univ.prod (isCompact_closedBall (0 : ι → ℝ) (Rn n))).prod
      (isCompact_closedBall (0 : ι → ℝ) (Rn n))).of_isClosed_subset
      (isClosed_le hVc continuous_const) fun z hz => ?_
    have hR0 : 0 ≤ Rn n := by simp only [hRn]; positivity
    have hs1 : ∑ j, |z.1.2 j| ≤ Rn n := by
      have := hz; simp only [hCn, mem_ofPred_eq, hVdef] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (z.2 j)]
    have hs2 : ∑ j, |z.2 j| ≤ Rn n := by
      have := hz; simp only [hCn, mem_ofPred_eq, hVdef] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (z.1.2 j)]
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      exact fun j => by rw [Real.norm_eq_abs]; exact (habs _ j).trans hs1
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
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
    have hR : 0 < Rn n := by simp only [hRn]; positivity
    have hsub : (Cn n)ᶜ ⊆ {z | Rn n ≤ V z} := fun z hz => by
      simp only [hCn, mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact hz.le
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV0) (hVint k).1 (Rn n)
    have h1 : (ρ k).real (Cn n)ᶜ ≤ (ρ k).real {z | Rn n ≤ V z} := measureReal_mono hsub
    have h2 : Rn n * (ρ k).real (Cn n)ᶜ ≤ 2 * Mt := by
      nlinarith [(hVint k).2, measureReal_nonneg (μ := ρ k) (s := (Cn n)ᶜ)]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hx0 : 0 ≤ (ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1) :=
      mul_nonneg measureReal_nonneg (by positivity)
    have h3 : (2 * Mt + 1) * ((ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1)) ≤ 2 * Mt := by
      have : Rn n * (ρ k).real (Cn n)ᶜ =
          (2 * Mt + 1) * ((ρ k).real (Cn n)ᶜ * ((n : ℝ) + 1)) := by simp only [hRn]; ring
      linarith
    by_contra hgt
    push Not at hgt
    nlinarith
  -- Prokhorov
  set ρP : ℕ → ProbabilityMeasure ((K × (ι → ℝ)) × (ι → ℝ)) := fun k => ⟨ρ (φ' k), hprob _⟩
    with hρP
  set Cρ : Set (ProbabilityMeasure ((K × (ι → ℝ)) × (ι → ℝ))) := {μ | ∀ n, μ (Cn n)ᶜ ≤ u n}
    with hCρ
  have hCρc : IsCompact Cρ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hCnc (Or.inr hCnm)
  have hρPC : ∀ k, ρP k ∈ Cρ := fun k n => by
    rw [← ProbabilityMeasure.toNNReal_measureReal_eq_coeFn]
    exact Real.toNNReal_le_toNNReal (hmass _ n)
  obtain ⟨ρl, -, ψ, hψ, hρ⟩ := hCρc.tendsto_subseq hρPC
  set θ : ℕ → ℕ := fun k => φ' (ψ k) with hθdef
  have hθtop : Tendsto θ atTop atTop := (hφ'.comp hψ).tendsto_atTop
  have hPθ : Tendsto (fun k => P (θ k)) atTop (𝓝 p) := hP'.comp hψ.tendsto_atTop
  -- the characteristic marginal: truncated laws converge to `ν`
  have hmargl : (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))).map Prod.fst = ν := by
    set νP : ProbabilityMeasure (K × (ι → ℝ)) := ⟨ν, inferInstance⟩
    set νk : ℕ → ProbabilityMeasure (K × (ι → ℝ)) := fun k =>
      ⟨ν.map (truncType ((θ k : ℝ) + 1)), inferInstance⟩ with hνk
    have hνlim : Tendsto νk atTop (𝓝 νP) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro F
      have heq : ∀ k, ∫ t, F t ∂(νk k : Measure (K × (ι → ℝ))) =
          ∫ t, F (truncType ((θ k : ℝ) + 1) t) ∂ν := fun k =>
        integral_map (continuous_truncType _).measurable.aemeasurable
          F.continuous.aestronglyMeasurable
      simp only [heq]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
        (fun k => (F.continuous.comp (continuous_truncType _)).aestronglyMeasurable)
        (integrable_const _) (fun k => Eventually.of_forall fun t => F.norm_coe_le_norm _) ?_
      filter_upwards [hν0] with t ht
      obtain ⟨L, hL⟩ := exists_nat_ge (∑ j, |t.2 j|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hθtop.eventually_ge_atTop L] with k hk
      have hmem : t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (θ k : ℝ) + 1) := ⟨ht, fun j => by
        have : (L : ℝ) ≤ θ k := Nat.cast_le.2 hk
        linarith [(le_abs_self (t.2 j)).trans ((habs t.2 j).trans hL)]⟩
      show F t = F (t.1, clampEndow ((θ k : ℝ) + 1) t.2)
      rw [clampEndow_of_mem_Icc hmem]
    have hT := ((ProbabilityMeasure.continuous_map (Ω := (K × (ι → ℝ)) × (ι → ℝ))
      continuous_fst).tendsto ρl).comp hρ
    have hconst : ∀ k, (ρP (ψ k)).map Prod.fst = νk k := fun k => by
      apply Subtype.ext
      exact hmarg _
    have hT' : Tendsto νk atTop (𝓝 (ρl.map Prod.fst)) := hT.congr hconst
    have := tendsto_nhds_unique hνlim hT'
    have h2 := congrArg (fun μ : ProbabilityMeasure (K × (ι → ℝ)) => (μ : Measure (K × (ι → ℝ)))) this
    simp only [ProbabilityMeasure.toMeasure_map] at h2
    exact h2.symm
  -- the support
  set Pset : Set (ι → ℝ) := priceSimplex ι with hPset
  have hPsetc : IsClosed Pset := isCompact_priceSimplex.isClosed
  have hD : IsClosed {z : (ι → ℝ) × ((K × (ι → ℝ)) × ℝ) × (ι → ℝ) | z.1 ∈ Pset ∧
      z.2.2 ∈ quasiDemand (prefOf (Wp (z.2.1.1.1, z.2.1.2))) z.1 (cost z.1 (posEndow z.2.1.1.2))} :=
    (hPsetc.preimage continuous_fst).inter (isClosed_quasiDemand_graph (K := (K × (ι → ℝ)) × ℝ)
      (U := fun w => Wp (w.1.1, w.2))
      (hWpc.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      (ω := fun w => posEndow w.1.2) (continuous_posEndow.comp (continuous_snd.comp continuous_fst)))
  set G : ℝ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun δ => {z | ∃ q ∈ Pset ∩ Metric.closedBall p δ,
    ∃ s ∈ Icc (0 : ℝ) δ, z.2 ∈ quasiDemand (prefOf (Wp (z.1.1, s))) q (cost q (posEndow z.1.2))}
    with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Q := (Pset ∩ Metric.closedBall p δ) ×ˢ Icc (0 : ℝ) δ with hQ
    have hQc : IsCompact Q := (isCompact_priceSimplex.inter_right
        Metric.isClosed_closedBall).prod isCompact_Icc
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    set H : Set (Q × ((K × (ι → ℝ)) × (ι → ℝ))) :=
      {w | ((w.1 : (ι → ℝ) × ℝ).1, ((w.2.1, (w.1 : (ι → ℝ) × ℝ).2), w.2.2)) ∈
        {z : (ι → ℝ) × ((K × (ι → ℝ)) × ℝ) × (ι → ℝ) | z.1 ∈ Pset ∧
          z.2.2 ∈ quasiDemand (prefOf (Wp (z.2.1.1.1, z.2.1.2))) z.1
            (cost z.1 (posEndow z.2.1.1.2))}}
      with hH
    have hHc : IsClosed H := by
      have c2 : Continuous fun w : Q × ((K × (ι → ℝ)) × (ι → ℝ)) =>
          ((w.1 : (ι → ℝ) × ℝ).1, ((w.2.1, (w.1 : (ι → ℝ) × ℝ).2), w.2.2)) :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
            (continuous_snd.comp continuous_snd))
      exact hD.preimage c2
    have hGH : G δ = Prod.snd '' H := by
      ext z
      constructor
      · rintro ⟨q, hq, s, hs, hdem⟩
        exact ⟨(⟨(q, s), hq, hs⟩, z), ⟨hq.1, hdem⟩, rfl⟩
      · rintro ⟨⟨⟨⟨q, s⟩, hq, hs⟩, z'⟩, ⟨-, hdem⟩, rfl⟩
        exact ⟨q, hq, s, hs, hdem⟩
    rw [hGH]
    exact isClosedMap_snd_of_compactSpace H hHc
  have hGfull : ∀ δ > 0, (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ)ᶜ = 0 := by
    intro δ hδ
    have hev : ∀ᶠ k in atTop, (ρP (ψ k) : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ) = 1 := by
      have hskδ : ∀ᶠ k in atTop, sk (θ k) < δ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθtop).eventually (gt_mem_nhds hδ)
      filter_upwards [hPθ (Metric.closedBall_mem_nhds p hδ), hskδ] with k hk hks
      rw [← prob_compl_eq_zero_iff (hGc δ).measurableSet]
      refine measure_eq_zero_iff_ae_notMem.2 ((hdem (θ k)).mono fun z hz hc => hc ?_)
      exact ⟨P (θ k), ⟨hPΔ _, hk⟩, sk (θ k), ⟨(hsk0 _).le, hks.le⟩,
        demand_subset_quasiDemand _ _ _ hz⟩
    have hls : (atTop.limsup fun k =>
        (ρP (ψ k) : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ)) ≤
        (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ (hGc δ)
    have hls1 : (atTop.limsup fun k =>
        (ρP (ψ k) : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ)) = 1 := by
      rw [Filter.limsup_congr hev, limsup_const]
    rw [hls1] at hls
    have h1 : (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ) = 1 := le_antisymm prob_le_one hls
    exact (prob_compl_eq_zero_iff (hGc δ).measurableSet).2 h1
  have hεpos : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  have hae0 : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))),
      z.2 ∈ quasiDemand (prefOf (U z.1.1)) p (cost p (posEndow z.1.2)) := by
    have hall : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))), ∀ m : ℕ, z ∈ G (1 / (m + 1)) :=
      ae_all_iff.2 fun m => (measure_eq_zero_iff_ae_notMem.1 (hGfull _ (hεpos m))).mono
        fun z hz => not_not.1 hz
    filter_upwards [hall] with z hz
    choose q hq s hs hdemz using hz
    have hlim0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hqp : Tendsto q atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hq m).2) hlim0
    have hs0 : Tendsto s atTop (𝓝 0) :=
      squeeze_zero (fun m => (hs m).1) (fun m => (hs m).2) hlim0
    have hmem := hD.mem_of_tendsto (hqp.prodMk_nhds
      (((tendsto_const_nhds (x := z.1)).prodMk_nhds hs0).prodMk_nhds
        (tendsto_const_nhds (x := z.2))))
      (Eventually.of_forall fun m => ⟨(hq m).1, hdemz m⟩)
    have h2 := hmem.2
    rw [hWp0] at h2
    exact h2
  have hν0l : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))), 0 ≤ z.1.2 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hmargl]; exact hν0)
  have hae : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))),
      z.2 ∈ quasiDemand (prefOf (U z.1.1)) p (cost p z.1.2) := by
    filter_upwards [hae0, hν0l] with z hz h0
    rwa [posEndow_of_nonneg h0] at hz
  -- the mean: Fatou by truncation, then Walras' law
  have hcut : ∀ (L : ℝ) (x : ℝ), 0 ≤ L → 0 ≤ x → max 0 (min L x) = min L x := fun L x hL hx =>
    max_eq_right (le_min hL hx)
  have hfL : ∀ (i : ι) (L : ℝ), 0 ≤ L → ∃ F : BoundedContinuousFunction
      ((K × (ι → ℝ)) × (ι → ℝ)) ℝ, ∀ z, F z = max 0 (min L (z.2 i)) := by
    intro i L hL
    refine ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun z : (K × (ι → ℝ)) × (ι → ℝ) => max 0 (min L (z.2 i)), by fun_prop⟩ L fun x y => ?_,
      fun z => rfl⟩
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]
    constructor
    · linarith [le_max_left 0 (min L (x.2 i)), max_le hL (min_le_left L (y.2 i))]
    · linarith [le_max_left 0 (min L (y.2 i)), max_le hL (min_le_left L (x.2 i))]
  have hxl : ∀ i, Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.2 i)
      (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) ∧
      ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) ≤ E i := by
    intro i
    refine integrable_and_integral_le_of_min ((measurable_pi_apply i).comp measurable_snd)
      (hae.mono fun z hz => hz.1.1 i) fun L => ?_
    obtain ⟨F, hF⟩ := hfL i L (Nat.cast_nonneg L)
    have hcongr : (fun z : (K × (ι → ℝ)) × (ι → ℝ) => min (L : ℝ) (z.2 i)) =ᵐ[(ρl : Measure _)]
        fun z => F z := by
      filter_upwards [hae] with z hz
      rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz.1.1 i)]
    rw [integral_congr_ae hcongr]
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) F
    refine le_of_tendsto' h1 fun k => ?_
    show ∫ z, F z ∂(ρ (θ k)) ≤ E i
    calc ∫ z, F z ∂(ρ (θ k)) ≤ ∫ z, z.2 i ∂(ρ (θ k)) :=
          integral_mono_ae (F.integrable _) ((hint' _).eval i) ((hx0 _).mono fun z hz => by
            rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz i)]; exact min_le_right _ _)
      _ ≤ E i := by rw [hmeanj]; exact hcle _ i (hlev _)
  have hel : ∀ i, Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.1.2 i)
      (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) ∧
      ∫ z, z.1.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) = E i := by
    intro i
    have hm : AEStronglyMeasurable (fun t : K × (ι → ℝ) => t.2 i)
        ((ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))).map Prod.fst) :=
      ((continuous_apply i).comp continuous_snd).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · have := (integrable_map_measure hm measurable_fst.aemeasurable).1 (by rw [hmargl]; exact hei i)
      exact this
    · rw [← integral_map measurable_fst.aemeasurable hm, hmargl]
  have hwal : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))), cost p z.2 = cost p z.1.2 :=
    hae.mono fun z hz => cost_eq_of_mem_quasiDemand (hmono z.1.1) hz
  have hsum : ∑ i, p i * ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) =
      ∑ i, p i * E i := by
    have h1 : ∫ z, cost p z.2 ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) =
        ∑ i, p i * ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) := by
      simp only [cost]
      rw [integral_finsetSum _ fun i _ => (hxl i).1.const_mul (p i)]
      simp only [integral_const_mul]
    have h2 : ∫ z, cost p z.1.2 ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) = ∑ i, p i * E i := by
      simp only [cost]
      rw [integral_finsetSum _ fun i _ => (hel i).1.const_mul (p i)]
      simp only [integral_const_mul, (hel _).2]
    rw [← h1, ← h2]
    exact integral_congr_ae hwal
  have hterm : ∀ i ∈ Finset.univ,
      0 ≤ p i * (E i - ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ)))) := fun i _ =>
    mul_nonneg (hpΔ.1 i) (sub_nonneg.2 (hxl i).2)
  have hzero : ∑ i, p i * (E i - ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ)))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, sub_self]
  have hfd := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hzero
  exact ⟨p, ρl, hpΔ, inferInstance, hmargl, hae, hwal, integrable_pi_iff.2 fun i => (hxl i).1,
    fun i => (hxl i).2, fun i => hfd i (Finset.mem_univ i)⟩


/-- **Equilibrium distributions with free disposal for monotone preferences**
(Hildenbrand 1974, §2.2): if moreover endowments are strictly positive
almost surely, the quasi-demand is the demand. Prices lie in the simplex and may
vanish; goods in excess supply are free. -/
theorem exists_freeDisposalEquilibriumDistribution [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, MonotonePref (prefOf (U t)))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hνpos : ∀ᵐ t ∂ν, ∀ i, 0 < t.2 i)
    (hint : Integrable (fun t => t.2) ν) (hagg : ∀ i, 0 < ∫ t, t.2 i ∂ν) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), p ∈ priceSimplex ι ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1.1)) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, t.2 i ∂ν) ∧
      ∀ i, p i * (∫ t, t.2 i ∂ν - ∫ z, z.2 i ∂ρ) = 0 := by
  have hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2 := hνpos.mono fun t ht i => (ht i).le
  obtain ⟨p, ρ, hp, hρ, hm, hq, -, hi, hle, hfd⟩ :=
    exists_quasiEquilibriumDistribution hU hmono ν hν0 hint hagg
  have hpos' : ∀ᵐ z ∂ρ, ∀ i, 0 < z.1.2 i := by
    have hmeas : MeasurableSet {t : K × (ι → ℝ) | ∀ i, 0 < t.2 i} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [hm]; exact hνpos)
  refine ⟨p, ρ, hp, hρ, hm, ?_, hi, hle, hfd⟩
  filter_upwards [hq, hpos'] with z hz hzp
  have hUt : Continuous (U z.1.1) := hU.comp (Continuous.prodMk_right _)
  refine mem_demand_of_mem_quasiDemand hUt hp.1 ?_ hz
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra h
    push Not at h
    have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith [hp.2]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (hzp i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hzp j)⟩

/-! ### Witness: Leontief traders with an excess of one good -/

/-- Leontief utility `min(x₀, x₁)`. -/
def leontief (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1)

theorem continuous_leontief : Continuous leontief := by
  unfold leontief; fun_prop

theorem monotonePref_leontief : MonotonePref (prefOf leontief) := by
  intro x y _ hxy
  have h : leontief x < leontief y := by
    unfold leontief
    rcases min_choice (y 0) (y 1) with h | h
    · rw [h]; exact lt_of_le_of_lt (min_le_left _ _) (hxy 0)
    · rw [h]; exact lt_of_le_of_lt (min_le_right _ _) (hxy 1)
  exact ⟨h.le, not_le.2 h⟩

/-- Leontief utility fails the free-good property, so the `p ≫ 0` theorems do
not apply. -/
theorem not_freeGoodImproves_leontief : ¬ FreeGoodImproves leontief := by
  intro h
  obtain ⟨y, hy0, hcy, huy⟩ := h ![1, 0] (fun j => by fin_cases j <;> simp) 1 (by simp)
    1 one_pos ![1, 1] (fun j => by fin_cases j <;> simp) (by simp [cost])
  simp only [cost, Fin.sum_univ_two] at hcy
  simp only [leontief] at huy
  have : y 0 < 1 := by simpa using hcy
  have h1 : min (y 0) (y 1) ≤ y 0 := min_le_left _ _
  simp at huy
  linarith [huy.1]

/-- At strictly positive prices a Leontief consumer demands equal amounts. -/
theorem leontief_demand_eq {p : Fin 2 → ℝ} (hp : PositivePrices p) {w : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ demand (prefOf leontief) p w) : x 0 = x 1 := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hcx : p 0 * x 0 + p 1 * x 1 ≤ w := by simpa [cost, Fin.sum_univ_two] using hx.1.2
  rcases lt_trichotomy (x 0) (x 1) with h | h | h
  · set δ := p 1 * (x 1 - x 0) / (p 0 + p 1) with hδ
    have hδ0 : 0 < δ := div_pos (mul_pos hp1 (sub_pos.2 h)) (by linarith)
    have hy : (![x 0 + δ, x 0 + δ] : Fin 2 → ℝ) ∈ budgetSet p w := by
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp <;> linarith [show (0 : ℝ) ≤ x 0 from hx.1.1 0]
      · simp only [cost, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (p 0 + p 1) * δ = p 1 * (x 1 - x 0) := by
          rw [hδ]; field_simp
        nlinarith
    have := hx.2 _ hy
    simp only [prefOf, leontief, Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at this
    have : min (x 0) (x 1) ≤ x 0 := min_le_left _ _
    linarith
  · exact h
  · set δ := p 0 * (x 0 - x 1) / (p 0 + p 1) with hδ
    have hδ0 : 0 < δ := div_pos (mul_pos hp0 (sub_pos.2 h)) (by linarith)
    have hy : (![x 1 + δ, x 1 + δ] : Fin 2 → ℝ) ∈ budgetSet p w := by
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> simp <;> linarith [show (0 : ℝ) ≤ x 1 from hx.1.1 1]
      · simp only [cost, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (p 0 + p 1) * δ = p 0 * (x 0 - x 1) := by
          rw [hδ]; field_simp
        nlinarith
    have := hx.2 _ hy
    simp only [prefOf, leontief, Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at this
    have : min (x 0) (x 1) ≤ x 1 := min_le_right _ _
    linarith

/-- The Leontief economy: a single type, every trader owns `(1, 2)`. -/
def leoLaw : Measure (unitInterval × (Fin 2 → ℝ)) := Measure.dirac (0, ![1, 2])

instance : IsProbabilityMeasure leoLaw := by unfold leoLaw; infer_instance

theorem integrable_leoLaw : Integrable (fun t : unitInterval × (Fin 2 → ℝ) => t.2) leoLaw := by
  unfold leoLaw; exact integrable_dirac eNorm_lt_top

theorem integral_leoLaw (i : Fin 2) :
    ∫ t, t.2 i ∂leoLaw = (![1, 2] : Fin 2 → ℝ) i := by
  unfold leoLaw
  rw [integral_dirac]

theorem leoLaw_pos : ∀ᵐ t ∂leoLaw, ∀ i, 0 < t.2 i := by
  unfold leoLaw
  rw [ae_dirac_iff]
  · intro i; fin_cases i <;> simp
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)

/-- **Witness (existence)**: the Leontief economy has an equilibrium
distribution with free disposal. -/
theorem leontief_exists :
    ∃ (p : Fin 2 → ℝ) (ρ : Measure ((unitInterval × (Fin 2 → ℝ)) × (Fin 2 → ℝ))),
      p ∈ priceSimplex (Fin 2) ∧ IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = leoLaw ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf leontief) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, t.2 i ∂leoLaw) ∧
      ∀ i, p i * (∫ t, t.2 i ∂leoLaw - ∫ z, z.2 i ∂ρ) = 0 :=
  exists_freeDisposalEquilibriumDistribution (U := fun _ => leontief)
    (continuous_leontief.comp continuous_snd) (fun _ => monotonePref_leontief) leoLaw leoLaw_pos
    integrable_leoLaw fun i => by rw [integral_leoLaw]; fin_cases i <;> simp

/-- **Witness (zero prices are needed)**: the Leontief economy has no
equilibrium distribution with strictly positive prices and exact market
clearing. -/
theorem leontief_no_positive_equilibrium :
    ¬ ∃ (p : Fin 2 → ℝ) (ρ : Measure ((unitInterval × (Fin 2 → ℝ)) × (Fin 2 → ℝ))),
      PositivePrices p ∧ IsProbabilityMeasure ρ ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf leontief) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ (∀ i, ∫ z, z.2 i ∂ρ = ∫ t, t.2 i ∂leoLaw) := by
  rintro ⟨p, ρ, hp, -, hd, -, hcl⟩
  have heq : ∫ z, z.2 0 ∂ρ = ∫ z, z.2 1 ∂ρ :=
    integral_congr_ae (hd.mono fun z hz => leontief_demand_eq hp hz)
  have h0 := hcl 0
  have h1 := hcl 1
  rw [integral_leoLaw] at h0 h1
  simp at h0 h1
  linarith

end DistExistence

end Econ
