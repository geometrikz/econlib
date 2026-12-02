/-
# Non-transitive preferences with integrable endowments

Extends `GE.OpenGraphDistribution` and `GE.OpenGraphAllocation` (strict
preferences that need be neither transitive nor complete, open graph jointly in
the type, convex upper sections, irreflexive, monotone) from endowments that are
continuous in a compact type and strictly positive for everyone to endowments
that are part of the characteristic `(t, e) ∈ K × ℝⁿ` and only **nonnegative and
integrable** (possibly unbounded, possibly zero for some agents). This moves the
hypotheses toward Khan–Vohra (1984).

## Main results

* `exists_truncStage_openGraph`: clamp endowments to `[0, M]`, add `δ` of every
  good, and solve the economy on the compact type space `K × [0, M]ⁿ`.
* `exists_quasiEquilibriumDistribution_openGraph`: prices in the simplex and a
  distribution with first marginal `ν` such that almost every bundle is in the
  quasi-demand `sMax` (affordable, and every strictly better `y ≥ 0` costs at
  least the wealth) and exhausts the budget; `∫ x ≤ ∫ e`; excess-supply goods
  are free.
* `exists_quasiEquilibriumAllocation_openGraph`: the same on any finite
  nonatomic population with a measurable characteristic map.
* `exists_quasiEquilibriumAllocation_openGraph_nontrivial`: with `∫ e ≫ 0`,
  positive-wealth agents have positive measure and are at a genuine demand.
* `exists_equilibriumAllocation_openGraph_integrable`: if moreover `e ≫ 0`
  almost everywhere, the quasi-demand is the demand: almost every bundle has no
  strictly better affordable bundle.
* Witness `cycQ_unbounded_allocation_exists`: Lebesgue traders `a ∈ [0, 1]` with
  pairwise distinct cyclic preferences `cycQ a` (`cycQ_injective`, `cycQ_cycle`,
  `cycQ_no_utility`) and the essentially unbounded (`unbEndow_ess_unbounded`)
  integrable endowment `(1 + a^(-1/2), 1)`.

## Proof

Stages with endowments clamped to `[0, k + 1]` plus `1/(k + 1)` of every good
(compact types, strictly positive endowments: `exists_equilibriumDistribution_openGraph`).
Tightness from Markov's inequality on characteristics and bundles, Prokhorov,
convergence of the truncated characteristic laws to `ν`, the closed `sMax` graph
with a wealth perturbation parameter, Fatou by truncation, and Walras' law. The
allocation form disintegrates the distribution and uses Lyapunov's theorem,
as in `GE.OpenGraphAllocation`.

## Scope

Quasi-equilibrium in general: an agent with zero wealth is only guaranteed that
better bundles are not strictly cheaper than her wealth. With `e ≫ 0` a.e. this
is a genuine equilibrium. Still stronger than Khan–Vohra in the type
regularity: preferences come from a compact metric family with a jointly open
graph and convex upper sections (convexity cannot be dropped:
`GE.OpenGraphNonconvex`). The quasi-equilibrium theorems assume no aggregate condition and
are then weak: if some good has zero aggregate endowment, putting all price
weight on it makes every wealth zero and `x = e` satisfies the conclusion. With
`∫ e ≫ 0` (`exists_quasiEquilibriumAllocation_openGraph_nontrivial`) agents
with positive wealth form a set of positive measure, and every such agent is at
a genuine demand. Clearing is with free disposal.
-/
module

public import EconLean.GE.OpenGraphAllocation
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

noncomputable section

namespace Econ

namespace OpenGraph

open Filter Topology Set MeasureTheory DistExistence Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- **A truncated stage.** Clamp endowments to `[0, M]`, add `δ` of every good,
and take a free-disposal equilibrium distribution of the resulting economy with
compact type space `K × [0, M]ⁿ`, recorded as a quasi-demand at the perturbed
wealth. -/
theorem exists_truncStage_openGraph [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), p ∈ priceSimplex ι ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν.map (truncType M) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ sMax (Q z.1.1) p (cost p (z.1.2 + fun _ => δ))) ∧
      Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.2) ρ ∧
      ∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, clampEndow M t.2 i ∂ν + δ := by
  classical
  set B : Set (ι → ℝ) := Icc (0 : ι → ℝ) (fun _ => M) with hBdef
  have : CompactSpace B := isCompact_iff_compactSpace.1 isCompact_Icc
  set K' := K × B
  set π : K × (ι → ℝ) → K' := fun t => (t.1, ⟨clampEndow M t.2, clampEndow_mem_Icc hM t.2⟩)
    with hπdef
  have hπc : Continuous π :=
    continuous_fst.prodMk (((continuous_clampEndow M).comp continuous_snd).subtype_mk _)
  set ι' : K' → K × (ι → ℝ) := fun s => (s.1, (s.2 : ι → ℝ)) with hι'def
  have hι'c : Continuous ι' := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hι'π : ι' ∘ π = truncType M := rfl
  set ν' : Measure K' := ν.map π with hν'
  have : IsProbabilityMeasure ν' := by rw [hν']; infer_instance
  set Q' : K' → (ι → ℝ) → (ι → ℝ) → Prop := fun s => Q s.1 with hQ'def
  have hQ' : IsOpen {w : K' × (ι → ℝ) × (ι → ℝ) | Q' w.1 w.2.2 w.2.1} :=
    hQ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  set ω' : K' → ι → ℝ := fun s => (s.2 : ι → ℝ) + fun _ => δ with hω'def
  have hω'c : Continuous ω' := (continuous_subtype_val.comp continuous_snd).add continuous_const
  have hω'pos : ∀ s i, 0 < ω' s i := fun s i => by
    have h0 : (0 : ℝ) ≤ (s.2 : ι → ℝ) i := s.2.2.1 i
    simp only [hω'def, Pi.add_apply]
    linarith
  obtain ⟨p, ρ', hp, hρ', hm', hmax, -, hi, hle, -⟩ :=
    exists_equilibriumDistribution_openGraph (K := K') hQ' (fun s => hconv s.1)
      (fun s => hirr s.1) (fun s => hmono s.1) hω'c hω'pos ν'
  set j : K' × (ι → ℝ) → (K × (ι → ℝ)) × (ι → ℝ) := fun z => (ι' z.1, z.2) with hjdef
  have hjc : Continuous j := (hι'c.comp continuous_fst).prodMk continuous_snd
  refine ⟨p, ρ'.map j, hp, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hjc.measurable]
    have : Prod.fst ∘ j = ι' ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hι'c.measurable measurable_fst, hm', hν',
      Measure.map_map hι'c.measurable hπc.measurable, hι'π]
  · rw [ae_map_iff hjc.measurable.aemeasurable]
    · exact hmax.mono fun z hz => ⟨hz.1.1, hz.1.2, fun y hy hlt => hz.2 y ⟨hy, hlt.le⟩⟩
    · have hD := (isClosed_sMax_graph (K := K × (ι → ℝ)) (Q := fun t => Q t.1)
        (hQ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        (ω := fun t => t.2 + fun _ => δ) (continuous_snd.add continuous_const))
      exact (hD.preimage (continuous_const.prodMk continuous_id :
        Continuous fun z : (K × (ι → ℝ)) × (ι → ℝ) => (p, z))).measurableSet
  · exact (integrable_map_measure continuous_snd.aestronglyMeasurable
      hjc.measurable.aemeasurable).2 hi
  · intro i
    have h1 : ∫ z, z.2 i ∂(ρ'.map j) = ∫ z, z.2 i ∂ρ' :=
      integral_map hjc.measurable.aemeasurable
        ((continuous_apply i).comp continuous_snd).aestronglyMeasurable
    have h2 : ∫ s, ω' s i ∂ν' = ∫ t, clampEndow M t.2 i ∂ν + δ := by
      rw [hν', integral_map hπc.measurable.aemeasurable (f := fun s => ω' s i)
        ((continuous_apply i).comp hω'c).aestronglyMeasurable]
      show ∫ t, (clampEndow M t.2 i + δ) ∂ν = _
      have hint : Integrable (fun t : K × (ι → ℝ) => clampEndow M t.2 i) ν :=
        Integrable.of_bound (((continuous_apply i).comp ((continuous_clampEndow M).comp
          continuous_snd)).aestronglyMeasurable) M (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_le]
            have h := clampEndow_mem_Icc hM t.2
            have h0 : (0 : ℝ) ≤ clampEndow M t.2 i := h.1 i
            exact ⟨by linarith, h.2 i⟩)
      rw [integral_add hint (integrable_const _)]
      simp
    rw [h1, ← h2]; exact hle i

/-- **Quasi-equilibrium distributions with non-transitive preferences and
integrable endowments.** Characteristics `(t, e)` lie in `K × ℝⁿ` (`K` compact
metric) with a probability distribution `ν` under which endowments are
nonnegative and integrable (possibly unbounded, possibly zero). Type `t` has a
strict preference `Q t` with a graph open jointly in `(t, x, y)`, convex upper
sections, irreflexive and monotone. Then there are prices `p` in the simplex and
a distribution `ρ` of characteristics and bundles with first marginal `ν` such
that almost every bundle is a quasi-demand (`sMax`: affordable, and no strictly
better bundle `y ≥ 0` costs strictly less than the wealth) and exhausts the
budget, `∫ x ≤ ∫ e`, and every good in excess supply is free. -/
theorem exists_quasiEquilibriumDistribution_openGraph [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2)
    (hint : Integrable (fun t => t.2) ν) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), p ∈ priceSimplex ι ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ sMax (Q z.1.1) p (cost p z.1.2)) ∧
      (∀ᵐ z ∂ρ, cost p z.2 = cost p z.1.2) ∧ Integrable (fun z => z.2) ρ ∧
      (∀ i, ∫ z, z.2 i ∂ρ ≤ ∫ t, t.2 i ∂ν) ∧
      ∀ i, p i * (∫ t, t.2 i ∂ν - ∫ z, z.2 i ∂ρ) = 0 := by
  classical
  have hei : ∀ i, Integrable (fun t : K × (ι → ℝ) => t.2 i) ν := fun i => hint.eval i
  set E : ι → ℝ := fun i => ∫ t, t.2 i ∂ν with hEdef
  set Mt : ℝ := ∑ i, E i with hMtdef
  have hE0 : ∀ i, 0 ≤ E i := fun i => integral_nonneg_of_ae (hν0.mono fun t ht => ht i)
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => hE0 i
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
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
  have hlev : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) + 1 := fun k => by positivity
  set sk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hskdef
  have hsk0 : ∀ k, 0 < sk k := fun k => by simp only [hskdef]; positivity
  have hsk1 : ∀ k, sk k ≤ 1 := fun k => by
    simp only [hskdef]
    rw [div_le_one (by positivity)]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  choose P ρ hPΔ hprob hmarg hdem hint' hmean using fun k : ℕ =>
    exists_truncStage_openGraph hQ hconv hirr hmono ν (hlev k) (hsk0 k)
  have hmeanj : ∀ k j, ∫ z, z.2 j ∂(ρ k) ≤ E j + sk k := fun k j =>
    (hmean k j).trans (by linarith [hcle _ j (hlev k)])
  have hx0 : ∀ k, ∀ᵐ z ∂(ρ k), 0 ≤ z.2 := fun k => (hdem k).mono fun z hz => hz.1
  have hsumle : ∀ k, ∫ z, ∑ j, z.2 j ∂(ρ k) ≤ Mt + n := by
    intro k
    rw [integral_finsetSum _ fun j _ => (hint' k).eval j]
    calc ∑ j, ∫ z, z.2 j ∂(ρ k) ≤ ∑ j, (E j + 1) :=
          Finset.sum_le_sum fun j _ => (hmeanj k j).trans (by linarith [hsk1 k])
      _ = Mt + n := by rw [Finset.sum_add_distrib]; simp [hMtdef, hndef]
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
  have habs : ∀ (v : ι → ℝ) j, |v j| ≤ ∑ m, |v m| := fun v j =>
    Finset.single_le_sum (f := fun m => |v m|) (fun m _ => abs_nonneg _) (Finset.mem_univ j)
  -- tightness: Markov's inequality on the size of characteristics and bundles
  set Bd : ℝ := 2 * Mt + n with hBd
  have hBd0 : 0 ≤ Bd := by simp only [hBd]; positivity
  set V : (K × (ι → ℝ)) × (ι → ℝ) → ℝ := fun z => ∑ j, |z.1.2 j| + ∑ j, |z.2 j| with hVdef
  have hVc : Continuous V := by simp only [hVdef]; fun_prop
  have hV0 : ∀ z, 0 ≤ V z := fun z => add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hVint : ∀ k, Integrable V (ρ k) ∧ ∫ z, V z ∂(ρ k) ≤ Bd := by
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
    have h2 : ∫ z, ∑ j, |z.2 j| ∂(ρ k) ≤ Mt + n := by
      rw [integral_congr_ae ((hx0 k).mono fun z hz => show ∑ j, |z.2 j| = ∑ j, z.2 j from
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (hz j))]
      exact hsumle k
    simp only [hBd]
    linarith
  set Rn : ℕ → ℝ := fun m => (Bd + 1) * ((m : ℝ) + 1) with hRn
  set Cn : ℕ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun m => {z | V z ≤ Rn m} with hCn
  have hCnc : ∀ m, IsCompact (Cn m) := by
    intro m
    refine ((isCompact_univ.prod (isCompact_closedBall (0 : ι → ℝ) (Rn m))).prod
      (isCompact_closedBall (0 : ι → ℝ) (Rn m))).of_isClosed_subset
      (isClosed_le hVc continuous_const) fun z hz => ?_
    have hR0 : 0 ≤ Rn m := by simp only [hRn]; positivity
    have hs1 : ∑ j, |z.1.2 j| ≤ Rn m := by
      have := hz; simp only [hCn, mem_ofPred_eq, hVdef] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (z.2 j)]
    have hs2 : ∑ j, |z.2 j| ≤ Rn m := by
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
  set u : ℕ → NNReal := fun m => ((1 : ℝ) / ((m : ℝ) + 1)).toNNReal with hudef
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (continuous_real_toNNReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hudef, Function.comp_def, one_div] using this
  have hmass : ∀ k m, (ρ k).real (Cn m)ᶜ ≤ 1 / ((m : ℝ) + 1) := by
    intro k m
    have hsub : (Cn m)ᶜ ⊆ {z | Rn m ≤ V z} := fun z hz => by
      simp only [hCn, mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact hz.le
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV0) (hVint k).1 (Rn m)
    have h1 : (ρ k).real (Cn m)ᶜ ≤ (ρ k).real {z | Rn m ≤ V z} := measureReal_mono hsub
    have h2 : Rn m * (ρ k).real (Cn m)ᶜ ≤ Bd := by
      have hR : 0 ≤ Rn m := by simp only [hRn]; positivity
      nlinarith [(hVint k).2, measureReal_nonneg (μ := ρ k) (s := (Cn m)ᶜ)]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have hx0' : 0 ≤ (ρ k).real (Cn m)ᶜ * ((m : ℝ) + 1) :=
      mul_nonneg measureReal_nonneg (by positivity)
    have h3 : (Bd + 1) * ((ρ k).real (Cn m)ᶜ * ((m : ℝ) + 1)) ≤ Bd := by
      have : Rn m * (ρ k).real (Cn m)ᶜ =
          (Bd + 1) * ((ρ k).real (Cn m)ᶜ * ((m : ℝ) + 1)) := by simp only [hRn]; ring
      linarith
    by_contra hgt
    push Not at hgt
    nlinarith
  -- Prokhorov
  set ρP : ℕ → ProbabilityMeasure ((K × (ι → ℝ)) × (ι → ℝ)) := fun k => ⟨ρ (φ k), hprob _⟩
    with hρP
  set Cρ : Set (ProbabilityMeasure ((K × (ι → ℝ)) × (ι → ℝ))) := {μ | ∀ m, μ (Cn m)ᶜ ≤ u m}
    with hCρ
  have hCρc : IsCompact Cρ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hCnc (Or.inr hCnm)
  have hρPC : ∀ k, ρP k ∈ Cρ := fun k m => by
    rw [← ProbabilityMeasure.toNNReal_measureReal_eq_coeFn]
    exact Real.toNNReal_le_toNNReal (hmass _ m)
  obtain ⟨ρl, -, ψ, hψ, hρ⟩ := hCρc.tendsto_subseq hρPC
  set θ : ℕ → ℕ := fun k => φ (ψ k) with hθdef
  have hθtop : Tendsto θ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hPθ : Tendsto (fun k => P (θ k)) atTop (𝓝 p) := hP.comp hψ.tendsto_atTop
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
  have hD : IsClosed {z : (ι → ℝ) × ((K × (ι → ℝ)) × ℝ) × (ι → ℝ) | z.1 ∈ priceSimplex ι ∧
      z.2.2 ∈ sMax (Q z.2.1.1.1) z.1 (cost z.1 (z.2.1.1.2 + fun _ => z.2.1.2))} :=
    (isCompact_priceSimplex.isClosed.preimage continuous_fst).inter
      (isClosed_sMax_graph (K := (K × (ι → ℝ)) × ℝ) (Q := fun w => Q w.1.1)
        (hQ.preimage (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd)))
        (ω := fun w => w.1.2 + fun _ => w.2)
        ((continuous_snd.comp continuous_fst).add (continuous_pi fun _ => continuous_snd)))
  set G : ℝ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun δ => {z | ∃ q ∈ priceSimplex ι ∩
    Metric.closedBall p δ, ∃ s ∈ Icc (0 : ℝ) δ, z.2 ∈ sMax (Q z.1.1) q (cost q (z.1.2 + fun _ => s))}
    with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Qs := (priceSimplex ι ∩ Metric.closedBall p δ) ×ˢ Icc (0 : ℝ) δ with hQs
    have hQc : IsCompact Qs := (isCompact_priceSimplex.inter_right
        Metric.isClosed_closedBall).prod isCompact_Icc
    have : CompactSpace Qs := isCompact_iff_compactSpace.1 hQc
    set H : Set (Qs × ((K × (ι → ℝ)) × (ι → ℝ))) :=
      {w | ((w.1 : (ι → ℝ) × ℝ).1, ((w.2.1, (w.1 : (ι → ℝ) × ℝ).2), w.2.2)) ∈
        {z : (ι → ℝ) × ((K × (ι → ℝ)) × ℝ) × (ι → ℝ) | z.1 ∈ priceSimplex ι ∧
          z.2.2 ∈ sMax (Q z.2.1.1.1) z.1 (cost z.1 (z.2.1.1.2 + fun _ => z.2.1.2))}}
      with hH
    have hHc : IsClosed H := by
      have c2 : Continuous fun w : Qs × ((K × (ι → ℝ)) × (ι → ℝ)) =>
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
      exact ⟨P (θ k), ⟨hPΔ _, hk⟩, sk (θ k), ⟨(hsk0 _).le, hks.le⟩, hz⟩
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
  have hae : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))),
      z.2 ∈ sMax (Q z.1.1) p (cost p z.1.2) := by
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
    have h0 : (z.1.2 + fun _ : ι => (0 : ℝ)) = z.1.2 := by funext i; simp
    simp only at h2
    rwa [h0] at h2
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
      (hae.mono fun z hz => hz.1 i) fun L => ?_
    obtain ⟨F, hF⟩ := hfL i L (Nat.cast_nonneg L)
    have hcongr : (fun z : (K × (ι → ℝ)) × (ι → ℝ) => min (L : ℝ) (z.2 i)) =ᵐ[(ρl : Measure _)]
        fun z => F z := by
      filter_upwards [hae] with z hz
      rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz.1 i)]
    rw [integral_congr_ae hcongr]
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) F
    have h2 : Tendsto (fun k => E i + sk (θ k)) atTop (𝓝 (E i)) := by
      have := (tendsto_const_nhds (x := E i)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hθtop)
      rw [add_zero] at this
      exact this
    refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
    show ∫ z, F z ∂(ρ (θ k)) ≤ E i + sk (θ k)
    calc ∫ z, F z ∂(ρ (θ k)) ≤ ∫ z, z.2 i ∂(ρ (θ k)) :=
          integral_mono_ae (F.integrable _) ((hint' _).eval i) ((hx0 _).mono fun z hz => by
            rw [hF, hcut _ _ (Nat.cast_nonneg L) (hz i)]; exact min_le_right _ _)
      _ ≤ E i + sk (θ k) := hmeanj _ i
  have hel : ∀ i, Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.1.2 i)
      (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) ∧
      ∫ z, z.1.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) = E i := by
    intro i
    have hm : AEStronglyMeasurable (fun t : K × (ι → ℝ) => t.2 i)
        ((ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))).map Prod.fst) :=
      ((continuous_apply i).comp continuous_snd).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure hm measurable_fst.aemeasurable).1 (by rw [hmargl]; exact hei i)
    · rw [← integral_map measurable_fst.aemeasurable hm, hmargl]
  have hwal : ∀ᵐ z ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))), cost p z.2 = cost p z.1.2 :=
    hae.mono fun z hz => cost_eq_of_mem_sMax (hmono z.1.1) hpΔ hz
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

/-- **Quasi-equilibrium allocations with non-transitive preferences and
integrable endowments** on a nonatomic probability space of traders. -/
theorem exists_quasiEquilibriumAllocation_openGraph_prob [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ᵐ a ∂μ, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ sMax (Q (c a).1) p (cost p (c a).2)) ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (c a).2) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ) ∧
      ∀ i, p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  classical
  set ν : Measure (K × (ι → ℝ)) := μ.map c with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hsnd : Continuous fun t : K × (ι → ℝ) => t.2 := continuous_snd
  have hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2 :=
    (ae_map_iff hc.aemeasurable (isClosed_le continuous_const hsnd).measurableSet).2 hc0
  have hνint : Integrable (fun t : K × (ι → ℝ) => t.2) ν :=
    (integrable_map_measure hsnd.aestronglyMeasurable hc.aemeasurable).2 hint
  have hecoord : ∀ i, ∫ t, t.2 i ∂ν = ∫ a, (c a).2 i ∂μ := fun i => by
    have := integral_map (μ := μ) hc.aemeasurable (f := fun t : K × (ι → ℝ) => t.2 i)
      ((continuous_apply i).comp hsnd).aestronglyMeasurable
    rw [hν, this]
  obtain ⟨p, ρ, hp, hρ, hm, hq, -, hi, hle, hfd⟩ :=
    exists_quasiEquilibriumDistribution_openGraph hQ hconv hirr hmono ν hν0 hνint
  set D : Set ((K × (ι → ℝ)) × (ι → ℝ)) := {z | z.2 ∈ sMax (Q z.1.1) p (cost p z.1.2)} with hD
  have hDc : IsClosed D :=
    (isClosed_sMax_graph (K := K × (ι → ℝ)) (Q := fun t => Q t.1)
      (hQ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (ω := fun t => t.2) continuous_snd).preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun z : (K × (ι → ℝ)) × (ι → ℝ) => (p, z))
  have hDm : MeasurableSet D := hDc.measurableSet
  have hdis : ν ⊗ₘ ρ.condKernel = ρ := by
    have := Measure.disintegrate ρ ρ.condKernel
    rwa [show ρ.fst = ν from hm] at this
  obtain ⟨g, hg, hgκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  have hgt : ∀ t, Measurable (g t) := fun t => hg.comp measurable_prodMk_left
  set g' : K × (ι → ℝ) → unitInterval → (ι → ℝ) :=
    fun t u => if (t, g t u) ∈ D then g t u else 0 with hg'def
  have hDpre : MeasurableSet {z : (K × (ι → ℝ)) × unitInterval | (z.1, g z.1 z.2) ∈ D} :=
    (measurable_fst.prodMk hg) hDm
  have hg' : Measurable (Function.uncurry g') := Measurable.ite hDpre hg measurable_const
  have hg'D : ∀ t u, (t, g t u) ∈ D → g' t u = g t u := fun t u h =>
    ite_eq_left_iff.2 fun h' => absurd h h'
  have hg'le : ∀ t u, ‖g' t u‖ ≤ ‖g t u‖ := by
    intro t u
    by_cases h : (t, g t u) ∈ D
    · rw [hg'D t u h]
    · simp only [hg'def, h, ite_false, norm_zero]; exact norm_nonneg _
  have hgood : ∀ᵐ t ∂ν, ∀ᵐ u ∂(volume : Measure unitInterval), (t, g t u) ∈ D := by
    have hd' : ∀ᵐ z ∂(ν ⊗ₘ ρ.condKernel), z ∈ D := by rw [hdis]; exact hq
    filter_upwards [(Measure.ae_compProd_iff hDm).1 hd'] with t ht
    rw [← hgκ t] at ht
    exact ae_of_ae_map (hgt t).aemeasurable ht
  have hkint : ∀ᵐ t ∂ν, ∫ u, g' t u = ∫ y, y ∂(ρ.condKernel t) := by
    filter_upwards [hgood] with t ht
    have hmap := integral_map (μ := (volume : Measure unitInterval)) (hgt t).aemeasurable
      (f := fun y : ι → ℝ => y) aestronglyMeasurable_id
    rw [← hgκ t, hmap]
    exact integral_congr_ae (ht.mono fun u hu => hg'D t u hu)
  have hmeanρ : ∫ z, z.2 ∂ρ = ∫ t, ∫ u, g' t u ∂volume ∂ν := by
    have hi' : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.2) (ν ⊗ₘ ρ.condKernel) := by
      rw [hdis]; exact hi
    rw [← hdis, Measure.integral_compProd hi']
    exact integral_congr_ae (hkint.mono fun t ht => ht.symm)
  have hgint : Integrable (Function.uncurry g) (ν.prod (volume : Measure unitInterval)) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    have h2 : ∀ t, ∫⁻ u, ‖g t u‖ₑ ∂(volume : Measure unitInterval) =
        ∫⁻ y, ‖y‖ₑ ∂(ρ.condKernel t) := fun t => by
      rw [← hgκ t, lintegral_map measurable_eNorm (hgt t)]
    show ∫⁻ z, ‖Function.uncurry g z‖ₑ ∂(ν.prod volume) < ⊤
    calc ∫⁻ z, ‖Function.uncurry g z‖ₑ ∂(ν.prod volume)
        = ∫⁻ t, ∫⁻ u, ‖g t u‖ₑ ∂(volume : Measure unitInterval) ∂ν :=
          lintegral_prod _ hg.eNorm.aemeasurable
      _ = ∫⁻ t, ∫⁻ y, ‖y‖ₑ ∂(ρ.condKernel t) ∂ν := lintegral_congr fun t => h2 t
      _ = ∫⁻ z, ‖z.2‖ₑ ∂ρ := by
          rw [← Measure.lintegral_compProd measurable_snd.eNorm, hdis]
      _ < ⊤ := hi.2
  have hg'int : Integrable (Function.uncurry g') (ν.prod (volume : Measure unitInterval)) :=
    hgint.mono hg'.aestronglyMeasurable (Eventually.of_forall fun z => hg'le z.1 z.2)
  set G : Ω → unitInterval → (ι → ℝ) := fun a u => g' (c a) u with hGdef
  have hΦ : Measurable fun z : Ω × unitInterval => (c z.1, z.2) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have hmapΦ : (μ.prod (volume : Measure unitInterval)).map (fun z => (c z.1, z.2)) =
      ν.prod (volume : Measure unitInterval) := by
    have := Measure.map_prod_map μ (volume : Measure unitInterval) hc measurable_id
    rw [Measure.map_id] at this
    rw [hν, this]
    rfl
  have hGprod : Integrable (Function.uncurry G) (μ.prod (volume : Measure unitInterval)) := by
    rw [← hmapΦ] at hg'int
    exact (integrable_map_measure hg'int.1 hΦ.aemeasurable).1 hg'int
  have hgoodpop : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ a ∂μ, (c a, g (c a) u) ∈ D := by
    have h1 : ∀ᵐ a ∂μ, ∀ᵐ u ∂(volume : Measure unitInterval), (c a, g (c a) u) ∈ D :=
      ae_of_ae_map hc.aemeasurable hgood
    have hset : MeasurableSet {x : Ω × unitInterval | (c x.1, g (c x.1) x.2) ∈ D} :=
      ((hc.comp measurable_fst).prodMk (hg.comp ((hc.comp measurable_fst).prodMk
        measurable_snd))) hDm
    exact (Measure.ae_ae_comm hset).1 h1
  set F : Ω → Set (ι → ℝ) := fun a => sMax (Q (c a).1) p (cost p (c a).2) with hF
  set S := Lyapunov.selectionIntegral μ F with hS
  have hSc : Convex ℝ S := Lyapunov.convex_selectionIntegral hμ F
  set v : unitInterval → ι → ℝ := fun u => ∫ a, G a u ∂μ with hvdef
  have hvS : ∀ᵐ u ∂(volume : Measure unitInterval), v u ∈ S := by
    filter_upwards [hgoodpop, hGprod.prod_left_ae] with u hu hiu
    refine ⟨fun a => G a u, hiu, hu.mono fun a ha => ?_, rfl⟩
    show g' (c a) u ∈ F a
    rw [hg'D _ _ ha]
    exact ha
  have hvint : Integrable v (volume : Measure unitInterval) := hGprod.integral_prod_right
  obtain ⟨x, hxint, hxF, hxeq⟩ := Barycenter.integral_mem_of_ae_mem hSc hvint hvS
  have hval : ∫ u, v u ∂(volume : Measure unitInterval) = ∫ z, z.2 ∂ρ := by
    have h1 : ∫ u, v u ∂(volume : Measure unitInterval) =
        ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ :=
      (integral_integral_swap hGprod).symm
    have h2 : ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ =
        ∫ t, ∫ u, g' t u ∂(volume : Measure unitInterval) ∂ν := by
      rw [hν, integral_map hc.aemeasurable
        (hg'.stronglyMeasurable.integral_prod_right).aestronglyMeasurable]
    rw [h1, h2, ← hmeanρ]
  have hxcoord : ∀ i, ∫ a, x a i ∂μ = ∫ z, z.2 i ∂ρ := fun i => by
    rw [← eval_integral (fun j => hxint.eval j), ← eval_integral (fun j => hi.eval j),
      ← hxeq, hval]
  refine ⟨p, hp, x, hxint, hxF, hxF.mono fun a ha => cost_eq_of_mem_sMax (hmono _) hp ha,
    fun i => ?_, fun i => ?_⟩
  · rw [hxcoord, ← hecoord]; exact hle i
  · rw [hxcoord, ← hecoord]; exact hfd i

/-- **Quasi-equilibrium allocations with non-transitive preferences and
integrable endowments** (towards Khan–Vohra 1984). Let `(Ω, μ)` be a finite
nonatomic measure space of traders and `c a = (type, endowment)` measurable, with
endowments nonnegative a.e. and integrable (possibly unbounded or zero). Types
have strict preferences with a graph open jointly in `(t, x, y)`, convex upper
sections, irreflexive and monotone. Then there are prices in the simplex and an
integrable allocation with almost every bundle in the quasi-demand `sMax` and
exhausting the budget, `∫ x ≤ ∫ e`, and every good in excess supply free. -/
theorem exists_quasiEquilibriumAllocation_openGraph [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ᵐ a ∂μ, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ sMax (Q (c a).1) p (cost p (c a).2)) ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (c a).2) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ) ∧
      ∀ i, p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  classical
  by_cases hc0' : μ univ = 0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 hc0'
    have hsimp : (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) ∈ priceSimplex ι :=
      ⟨fun i => inv_nonneg.2 (Nat.cast_nonneg _), by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)⟩
    refine ⟨_, hsimp, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hμ0]
  have hctop : μ univ ≠ ⊤ := measure_ne_top μ univ
  set μ' : Measure Ω := (μ univ)⁻¹ • μ with hμ'
  have hcinv0 : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hctop
  have hcinvtop : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0'
  have hμ'prob : IsProbabilityMeasure μ' := ⟨by
    simp only [hμ', smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc0' hctop⟩
  have hμ'na : Lyapunov.Nonatomic μ' :=
    Lyapunov.Nonatomic.of_absolutelyContinuous hμ (Measure.smul_absolutelyContinuous)
  have hr : 0 < ((μ univ)⁻¹).toReal := ENNReal.toReal_pos hcinv0 hcinvtop
  have hsc : ∀ f : Ω → ℝ, ∫ a, f a ∂μ' = ((μ univ)⁻¹).toReal * ∫ a, f a ∂μ := fun f => by
    rw [hμ', integral_smul_measure, smul_eq_mul]
  have hae : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ', P a) → ∀ᵐ a ∂μ, P a := fun h => by
    rw [ae_iff] at h ⊢
    simpa [hμ', hcinv0] using h
  have hae' : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ, P a) → ∀ᵐ a ∂μ', P a := fun h =>
    (Measure.smul_absolutelyContinuous).ae_le h
  obtain ⟨p, hp, x, hxint, hxmax, hxc, hxle, hxfd⟩ :=
    exists_quasiEquilibriumAllocation_openGraph_prob hμ'na hQ hconv hirr hmono hc (hae' hc0)
      (hint.smul_measure hcinvtop)
  refine ⟨p, hp, x, (integrable_smul_measure hcinv0 hcinvtop).1 hxint, hae hxmax, hae hxc,
    fun i => ?_, fun i => ?_⟩
  · have h := hxle i
    rw [hsc, hsc] at h
    exact le_of_mul_le_mul_left h hr
  · have h := hxfd i
    rw [hsc, hsc, ← mul_sub, mul_left_comm] at h
    exact (mul_eq_zero.1 h).resolve_left hr.ne'

/-- **Non-trivial quasi-equilibrium allocations**: under the aggregate condition
`∫ e ≫ 0`, in addition to the conclusions of
`exists_quasiEquilibriumAllocation_openGraph`, almost every agent with positive
wealth has no strictly better affordable bundle (genuine demand), and the agents
with positive wealth form a set of positive measure. -/
theorem exists_quasiEquilibriumAllocation_openGraph_nontrivial [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ᵐ a ∂μ, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ sMax (Q (c a).1) p (cost p (c a).2)) ∧
      (∀ᵐ a ∂μ, 0 < cost p (c a).2 → ∀ y ∈ budgetSet p (cost p (c a).2), ¬ Q (c a).1 y (x a)) ∧
      0 < μ {a | 0 < cost p (c a).2} ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (c a).2) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ) ∧
      ∀ i, p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  obtain ⟨p, hp, x, hxint, hxmax, hxc, hxle, hxfd⟩ :=
    exists_quasiEquilibriumAllocation_openGraph hμ hQ hconv hirr hmono hc hc0 hint
  have hsec : ∀ t x, IsOpen {y | Q t y x} := fun t x =>
    hQ.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine ⟨p, hp, x, hxint, hxmax, hxmax.mono fun a ha hw =>
    not_pref_of_mem_sMax (hsec _) hp.1 hw ha, ?_, hxc, hxle, hxfd⟩
  -- the aggregate wealth is positive
  have hcm : Measurable fun a => cost p (c a).2 :=
    (continuous_cost_pair.comp (continuous_const.prodMk continuous_snd)).measurable.comp hc
  have hwint : Integrable (fun a => cost p (c a).2) μ := by
    simp only [cost]
    exact integrable_finsetSum _ fun i _ => (hint.eval i).const_mul (p i)
  have hW : ∫ a, cost p (c a).2 ∂μ = cost p (fun i => ∫ a, (c a).2 i ∂μ) := by
    simp only [cost]
    rw [integral_finsetSum _ fun i _ => (hint.eval i).const_mul (p i)]
    simp only [integral_const_mul]
  have hWpos : 0 < ∫ a, cost p (c a).2 ∂μ := by
    rw [hW]; exact cost_pos_of_mem_priceSimplex hp hagg
  have hw0 : ∀ᵐ a ∂μ, 0 ≤ cost p (c a).2 := hc0.mono fun a ha =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ha i)
  rw [integral_pos_iff_support_of_nonneg_ae hw0 hwint] at hWpos
  refine hWpos.trans_le (measure_mono_ae (hw0.mono fun a ha hs => ?_))
  exact lt_of_le_of_ne ha (Ne.symm hs)

/-- **Equilibrium allocations with non-transitive preferences and integrable,
almost surely strictly positive endowments**: with `e ≫ 0` a.e., the
quasi-demand is the demand, so almost every bundle is affordable with no
strictly better affordable bundle. -/
theorem exists_equilibriumAllocation_openGraph_integrable [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hcpos : ∀ᵐ a ∂μ, ∀ i, 0 < (c a).2 i)
    (hint : Integrable (fun a => (c a).2) μ) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ budgetSet p (cost p (c a).2) ∧
        ∀ y ∈ budgetSet p (cost p (c a).2), ¬ Q (c a).1 y (x a)) ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (c a).2) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ) ∧
      ∀ i, p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  obtain ⟨p, hp, x, hxint, hxmax, hxc, hxle, hxfd⟩ :=
    exists_quasiEquilibriumAllocation_openGraph hμ hQ hconv hirr hmono hc
      (hcpos.mono fun a ha i => (ha i).le) hint
  have hsec : ∀ t x, IsOpen {y | Q t y x} := fun t x =>
    hQ.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine ⟨p, hp, x, hxint, ?_, hxc, hxle, hxfd⟩
  filter_upwards [hxmax, hcpos] with a ha hpos
  exact ⟨⟨ha.1, ha.2.1⟩, not_pref_of_mem_sMax (hsec _) hp.1
    (cost_pos_of_mem_priceSimplex hp hpos) ha⟩

/-! ### Witness: cyclic traders with unbounded endowments -/

/-- Endowment of trader `a`: `(1 + a^(-1/2), 1)`, unbounded near `a = 0` but
integrable on `[0, 1]`. -/
def unbEndow (a : ℝ) : Fin 2 → ℝ := ![1 + a ^ (-(1 / 2 : ℝ)), 1]

/-- Characteristic of trader `a ∈ [0, 1]`: own type `a` and endowment `unbEndow a`. -/
def unbChar (a : ℝ) : unitInterval × (Fin 2 → ℝ) := (DistExistence.idType a, unbEndow a)

theorem measurable_unbChar : Measurable unbChar := by
  refine DistExistence.measurable_idType.prodMk (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · simp only [unbEndow]
    exact measurable_const.add (measurable_id.pow_const _)
  · simp only [unbEndow]; exact measurable_const

theorem unbChar_pos : ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ i, 0 < (unbChar a).2 i := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha i
  fin_cases i
  · simp only [unbChar, unbEndow]
    have := Real.rpow_nonneg ha.1 (-(1 / 2 : ℝ))
    simp; linarith
  · simp [unbChar, unbEndow]

theorem integrable_unbChar :
    Integrable (fun a => (unbChar a).2) (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine integrable_pi_iff.2 fun i => ?_
  fin_cases i
  · have hr : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Icc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have := (integrable_const (1 : ℝ)).add hr
    simpa [unbChar, unbEndow] using this
  · simp [unbChar, unbEndow]

/-- The endowments are **unbounded**. -/
theorem unbEndow_unbounded (M : ℝ) : ∃ a ∈ Ioc (0 : ℝ) 1, M < unbEndow a 0 := by
  set c : ℝ := |M| + 1 with hc
  have hc1 : 1 ≤ c := by simp only [hc]; linarith [abs_nonneg M]
  have hc0 : 0 < c := by linarith
  refine ⟨(c ^ 2)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩, ?_⟩
  have h1 : ((c ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = c := by
    rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hc0.le]
  simp only [unbEndow, Matrix.cons_val_zero, h1]
  linarith [le_abs_self M]

/-- The endowments are **essentially unbounded**: every level is exceeded on a set
of positive Lebesgue measure in `[0, 1]`. -/
theorem unbEndow_ess_unbounded (M : ℝ) :
    0 < (volume.restrict (Icc (0 : ℝ) 1)) {a | M < unbEndow a 0} := by
  set c : ℝ := |M| + 1 with hc
  have hc1 : 1 ≤ c := by simp only [hc]; linarith [abs_nonneg M]
  have hc0 : 0 < c := by linarith
  have hb : 0 < (c ^ 2)⁻¹ := by positivity
  have hb1 : (c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have h1 : ((c ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = c := by
    rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hc0.le]
  have hsub : Ioo 0 (c ^ 2)⁻¹ ⊆ Icc (0 : ℝ) 1 ∩ {a | M < unbEndow a 0} := fun a ha => by
    refine ⟨⟨ha.1.le, ha.2.le.trans hb1⟩, ?_⟩
    have h2 : c < a ^ (-(1 / 2 : ℝ)) := by
      rw [← h1]; exact Real.rpow_lt_rpow_of_neg ha.1 ha.2 (by norm_num)
    show M < unbEndow a 0
    simp only [unbEndow, Matrix.cons_val_zero]
    linarith [le_abs_self M]
  rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  simpa using hb

/-- **Witness**: traders `a ∈ [0, 1]` (Lebesgue measure), trader `a` with the
cyclic preference `cycQ a` (pairwise distinct, none representable by a utility)
and the unbounded integrable endowment `(1 + a^(-1/2), 1)`: an equilibrium
allocation exists. -/
theorem cycQ_unbounded_allocation_exists :
    ∃ p ∈ priceSimplex (Fin 2), ∃ x : ℝ → Fin 2 → ℝ,
      Integrable x (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)),
        x a ∈ budgetSet p (cost p (unbChar a).2) ∧
        ∀ y ∈ budgetSet p (cost p (unbChar a).2), ¬ cycQ (unbChar a).1 y (x a)) ∧
      (∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), cost p (x a) = cost p (unbChar a).2) ∧
      (∀ i, ∫ a, x a i ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤
        ∫ a, (unbChar a).2 i ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ i, p i * (∫ a, (unbChar a).2 i ∂(volume.restrict (Icc (0 : ℝ) 1)) -
        ∫ a, x a i ∂(volume.restrict (Icc (0 : ℝ) 1))) = 0 :=
  exists_equilibriumAllocation_openGraph_integrable Lyapunov.nonatomic_volume_Icc isOpen_cycQ
    convex_cycQ irrefl_cycQ mono_cycQ measurable_unbChar unbChar_pos integrable_unbChar

end OpenGraph

end Econ
