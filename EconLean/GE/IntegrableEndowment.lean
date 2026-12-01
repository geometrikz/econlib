/-
# Equilibrium distributions with unbounded integrable endowments

Batches 8 and 10 (`DistributionalExistence`, `AggregateEndowment`) let types
range over a compact metric space `K` and made the endowment a continuous
function of the type, so endowments were bounded. Aumann (1966) and
Hildenbrand (1974, §2.1) only ask that endowments be **integrable**. Here the
endowment becomes part of the agent's characteristic: an agent is a pair
`(t, e)` of a preference type `t ∈ K` and an endowment `e ∈ ℝ^ι`, and the
economy is a Borel probability measure `ν` on `K × ℝ^ι` with `e ≥ 0`
almost surely, `∫ e dν` finite and strictly positive in every coordinate.

## Main result

* `exists_equilibriumDistribution_of_integrable`: such an economy has an
  equilibrium distribution: a price `p ≫ 0` and a probability measure `ρ`
  on characteristics × bundles with characteristic marginal `ν`, almost
  every bundle demanded at `p` by its owner, and mean bundle equal to the mean
  endowment. No convexity of preferences is needed.

## Scope

Preferences still come from a compact metric family of jointly continuous,
strongly monotone utilities (Hildenbrand allows any measurable field of
monotone preferences). The result is distributional (Hart–Hildenbrand–Kohlberg);
realizing it as an individual allocation on an atomless population with
unbounded endowments (Aumann 1966) is not covered in this file.

## Proof

1. Truncate endowments at level `M` (`clampEndow`); the truncated economy has
   a compact space of characteristics, so batch 10 applies
   (`exists_truncStage`).
2. The limit price is strictly positive: if a good were free, a positive mass
   of agents with bounded endowment of positive value would demand more than
   the whole economy owns (`eventually_lt_sum_of_mem_demand_of_cost_pos`).
3. Tightness: by Markov's inequality the stages put little mass where
   endowments or bundles are large, so Prokhorov gives a weakly convergent
   subsequence. The characteristic marginals converge to `ν` by dominated
   convergence.
4. The portmanteau theorem and the closed demand graph give the support
   condition. Fatou-type truncation gives `∫ x dρ ≤ ∫ e dν` coordinatewise,
   and Walras' law with `p ≫ 0` turns this into equality.

## Witness

`uTilt_logLaw_exists_equilibriumDistribution`: agent `a ∈ [0,1]` (Lebesgue) has
the non-convex utility `uTilt a` and `-log a` of both goods, an exponentially
distributed amount: unbounded (`not_ae_le_logLaw`) with mean `1`.
-/
module

public import EconLean.GE.AggregateEndowment
public import EconLean.GE.AumannGivenTypes
public import EconLean.GE.FreeGoodDemand
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset MeasureTheory

variable {ι : Type*}

/-- Clamp every coordinate of an endowment to `[0, M]`. -/
def clampEndow (M : ℝ) (e : ι → ℝ) : ι → ℝ := fun i => max 0 (min M (e i))

/-- The positive part of an endowment, coordinatewise. -/
def posEndow (e : ι → ℝ) : ι → ℝ := fun i => max 0 (e i)

/-- Truncate the endowment component of a characteristic. -/
def truncType {K : Type*} (M : ℝ) (t : K × (ι → ℝ)) : K × (ι → ℝ) := (t.1, clampEndow M t.2)

theorem continuous_clampEndow (M : ℝ) : Continuous (clampEndow (ι := ι) M) := by
  unfold clampEndow; fun_prop

theorem continuous_posEndow : Continuous (posEndow (ι := ι)) := by
  unfold posEndow; fun_prop

theorem continuous_truncType {K : Type*} [TopologicalSpace K] (M : ℝ) :
    Continuous (truncType (K := K) (ι := ι) M) :=
  continuous_fst.prodMk ((continuous_clampEndow M).comp continuous_snd)

theorem clampEndow_mem_Icc {M : ℝ} (hM : 0 ≤ M) (e : ι → ℝ) :
    clampEndow M e ∈ Icc (0 : ι → ℝ) (fun _ => M) :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le hM (min_le_left _ _)⟩

theorem posEndow_nonneg (e : ι → ℝ) : 0 ≤ posEndow e := fun _ => le_max_left _ _

theorem posEndow_of_nonneg {e : ι → ℝ} (he : 0 ≤ e) : posEndow e = e :=
  funext fun i => max_eq_right (he i)

theorem clampEndow_of_mem_Icc {M : ℝ} {e : ι → ℝ} (he : e ∈ Icc (0 : ι → ℝ) (fun _ => M)) :
    clampEndow M e = e :=
  funext fun i => by simp only [clampEndow]; rw [min_eq_right (he.2 i)]; exact max_eq_right (he.1 i)

theorem clampEndow_le_posEndow (M : ℝ) (e : ι → ℝ) (i : ι) :
    clampEndow M e i ≤ posEndow e i :=
  max_le_max le_rfl (min_le_right _ _)

theorem clampEndow_mono {M M' : ℝ} (h : M ≤ M') (e : ι → ℝ) (i : ι) :
    clampEndow M e i ≤ clampEndow M' e i :=
  max_le_max le_rfl (min_le_min_right _ h)

/-- **Fatou by truncation.** A measurable function, nonnegative almost
everywhere, whose truncations `min L f` all have integral at most `C`, is
integrable with integral at most `C`. -/
theorem integrable_and_integral_le_of_min {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) {C : ℝ}
    (h : ∀ L : ℕ, ∫ x, min (L : ℝ) (f x) ∂μ ≤ C) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  have hgm : ∀ L : ℕ, Measurable fun x => min (L : ℝ) (f x) := fun L =>
    measurable_const.min hf
  have hgint : ∀ L : ℕ, Integrable (fun x => min (L : ℝ) (f x)) μ := fun L =>
    Integrable.of_bound (hgm L).aestronglyMeasurable L (hf0.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_min (Nat.cast_nonneg L) hx], min_le_left _ _⟩)
  have hg0 : ∀ L : ℕ, ∀ᵐ x ∂μ, 0 ≤ min (L : ℝ) (f x) := fun L =>
    hf0.mono fun x hx => le_min (Nat.cast_nonneg L) hx
  have hmono : ∀ x, Monotone fun L : ℕ => min (L : ℝ) (f x) := fun x a b hab =>
    min_le_min_right _ (Nat.cast_le.2 hab)
  have htend : ∀ x, Tendsto (fun L : ℕ => min (L : ℝ) (f x)) atTop (𝓝 (f x)) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun L hL =>
      (min_eq_right (hN.trans (Nat.cast_le.2 hL))).symm⟩)
  have hfin : HasFiniteIntegral f μ := by
    rw [hasFiniteIntegral_iff_ofReal hf0]
    have hsup : ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
        ⨆ L : ℕ, ∫⁻ x, ENNReal.ofReal (min (L : ℝ) (f x)) ∂μ := by
      rw [← lintegral_iSup (fun L => (hgm L).ennreal_ofReal)
        (fun a b hab x => ENNReal.ofReal_le_ofReal (hmono x hab))]
      congr 1
      funext x
      exact (iSup_eq_of_tendsto (fun a b hab => ENNReal.ofReal_le_ofReal (hmono x hab))
        ((ENNReal.continuous_ofReal.tendsto _).comp (htend x))).symm
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun L => ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgint L) (hg0 L)]
    exact ENNReal.ofReal_le_ofReal (h L)
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable, hfin⟩
  refine ⟨hfi, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hgint hfi
    (Eventually.of_forall hmono) (Eventually.of_forall htend)) h⟩

/-- **One truncation stage.** With endowments clamped to `[0, M]` the space of
characteristics `K × [0, M]^ι` is compact, so the aggregate-endowment existence
theorem applies. The resulting equilibrium distribution lives on
`(K × ℝ^ι) × ℝ^ι`, has characteristic marginal the law of the truncated
characteristic, and normalized prices. Wealth is written with `posEndow` so that
the demand graph is closed on all of `K × ℝ^ι`; on the support (endowments in
`[0, M]`) `posEndow` is the identity. -/
theorem exists_truncStage [Fintype ι] [Nonempty ι] [DecidableEq ι] {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    (hagg : ∀ i, 0 < ∫ t, clampEndow M t.2 i ∂ν) :
    ∃ (P : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), P ∈ priceSimplex ι ∧
      PositivePrices P ∧ IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν.map (truncType M) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1.1)) P (cost P (posEndow z.1.2))) ∧
      Integrable (fun z => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, clampEndow M t.2 ∂ν := by
  set S : Set (ι → ℝ) := Icc (0 : ι → ℝ) (fun _ => M) with hS
  have hSc : IsCompact S := isCompact_Icc
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hSm : MeasurableSet S := measurableSet_Icc
  set c : K × (ι → ℝ) → K × S := fun t => (t.1, ⟨clampEndow M t.2, clampEndow_mem_Icc hM t.2⟩)
    with hcdef
  have hcc : Continuous c :=
    continuous_fst.prodMk (((continuous_clampEndow M).comp continuous_snd).subtype_mk _)
  set ν' : Measure (K × S) := ν.map c with hν'
  have : IsProbabilityMeasure ν' := inferInstance
  set U' : K × S → (ι → ℝ) → ℝ := fun z => U z.1 with hU'
  have hU'c : Continuous (Function.uncurry U') :=
    hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  set ω' : K × S → ι → ℝ := fun z => (z.2 : ι → ℝ) with hω'
  have hω'c : Continuous ω' := continuous_subtype_val.comp continuous_snd
  have hω'0 : ∀ z, 0 ≤ ω' z := fun z => z.2.2.1
  have hint' : ∀ i, ∫ z, ω' z i ∂ν' = ∫ t, clampEndow M t.2 i ∂ν := fun i => by
    have := integral_map (μ := ν) hcc.measurable.aemeasurable (f := fun z => ω' z i)
      ((continuous_apply i).comp hω'c).aestronglyMeasurable
    rw [hν', this]
  obtain ⟨p, ρ', hp, hρ', hmarg, hdem, hint, hmean⟩ :=
    exists_equilibriumDistribution_of_integral_pos hU'c (fun z => hmono z.1) hω'c hω'0 ν'
      fun i => by rw [hint' i]; exact hagg i
  obtain ⟨q, hqΔ, hqpos, hq⟩ := exists_mem_priceSimplex_demand_eq hp
  set g : (K × S) × (ι → ℝ) → (K × (ι → ℝ)) × (ι → ℝ) :=
    fun z => ((z.1.1, (z.1.2 : ι → ℝ)), z.2) with hgdef
  have hg : MeasurableEmbedding g :=
    (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hSm)).prodMap
      MeasurableEmbedding.id
  refine ⟨q, ρ'.map g, hqΔ, hqpos, inferInstance, ?_, ?_,
    ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg.measurable]
    have hj : Measurable fun t : K × S => (t.1, (t.2 : ι → ℝ)) :=
      measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
    have : (Prod.fst ∘ g) = (fun t : K × S => (t.1, (t.2 : ι → ℝ))) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hj measurable_fst, hmarg, hν', Measure.map_map hj hcc.measurable]
    rfl
  · rw [hg.ae_map_iff]
    filter_upwards [hdem] with z hz
    rw [hq]
    simp only [hgdef]
    rw [posEndow_of_nonneg z.1.2.2.1]
    exact hz
  · rw [hg.integrable_map_iff]
    exact hint
  · rw [hg.integral_map]
    rw [hmean]
    have hci : ∀ i, Integrable (fun t : K × (ι → ℝ) => clampEndow M t.2 i) ν := fun i =>
      Integrable.of_bound (((continuous_apply i).comp ((continuous_clampEndow M).comp
        continuous_snd)).aestronglyMeasurable) M (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_le]
          have := clampEndow_mem_Icc hM t.2
          have h0 : (0 : ℝ) ≤ clampEndow M t.2 i := this.1 i
          exact ⟨by linarith, this.2 i⟩)
    have hωi : ∀ i, Integrable (fun z => ω' z i) ν' := fun i =>
      Integrable.of_bound (((continuous_apply i).comp hω'c).aestronglyMeasurable) M
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_le]
          have h0 : (0 : ℝ) ≤ ω' z i := z.2.2.1 i
          exact ⟨by linarith, z.2.2.2 i⟩)
    funext i
    rw [eval_integral hωi, eval_integral hci, hint' i]

/-- **Existence of an equilibrium distribution with integrable endowments and
monotone preferences** (Hart–Hildenbrand–Kohlberg 1974, Hildenbrand 1974, §2.1,
for preferences from a compact metric family of jointly continuous, not
necessarily convex utilities). Types need only be **monotone** (strictly more
of every good is strictly better) and satisfy `FreeGoodImproves` (no demand when
a good is free and wealth is positive); this covers strongly monotone and
Cobb–Douglas-type utilities. This is the distributional form: `ν` may have
atoms. An agent's characteristic is a pair `(t, e)` of a type `t ∈ K` and an
endowment `e ∈ ℝ^ι`; `e ≥ 0` almost surely, integrable (possibly unbounded),
`∫ e dν ≫ 0`. Then there is a price `p ≫ 0` and a probability measure `ρ` on
characteristics × bundles with characteristic marginal `ν`, almost every
`((t, e), x)` has `x` in type `t`'s demand at `p` with wealth `p · e`, and the
mean bundle equals the mean endowment.

Proof: perturb the utilities to `U t + s · Σ x` (strongly monotone for `s > 0`),
truncate endowments, and pass to the limit along `s → 0`, truncation level `→ ∞`;
the perturbation level is a coordinate of the (closed) demand graph. -/
theorem exists_equilibriumDistribution_of_integrable_of_monotone [Fintype ι] [Nonempty ι]
    [DecidableEq ι]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, MonotonePref (prefOf (U t))) (hfree : ∀ t, FreeGoodImproves (U t))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2)
    (hint : Integrable (fun t => t.2) ν) (hagg : ∀ i, 0 < ∫ t, t.2 i ∂ν) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), PositivePrices p ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1.1)) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, t.2 ∂ν := by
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
  -- the limit price is strictly positive
  have hpos : PositivePrices p := by
    intro i
    by_contra hle
    have hpi : p i = 0 := le_antisymm (not_lt.1 hle) (hpΔ.1 i)
    set f : K × (ι → ℝ) → ℝ := fun t => cost p t.2 with hfdef
    have hfc : Continuous f := by
      simp only [hfdef, cost]
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd)
    have hf0 : ∀ᵐ t ∂ν, 0 ≤ f t := hν0.mono fun t ht =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hpΔ.1 j) (ht j)
    have hfint : 0 < ∫ t, f t ∂ν := by
      have : ∫ t, f t ∂ν = ∑ j, p j * E j := by
        simp only [hfdef, cost]
        rw [integral_finsetSum _ fun j _ => (hei j).const_mul (p j)]
        simp only [integral_const_mul, hEdef]
      rw [this]
      obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
        by_contra h
        push Not at h
        have := hpΔ.2
        have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
        linarith
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hpΔ.1 j) (hagg j).le)
        ⟨j, mem_univ j, mul_pos hj (hagg j)⟩
    obtain ⟨η, hη, L, hA⟩ : ∃ η > 0, ∃ L : ℕ,
        0 < ν {t | η ≤ f t ∧ t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))} := by
      by_contra h
      push Not at h
      have hnull : ν {t | 0 < f t ∧ 0 ≤ t.2} = 0 := by
        have hsub : {t : K × (ι → ℝ) | 0 < f t ∧ 0 ≤ t.2} ⊆ ⋃ m : ℕ, ⋃ L : ℕ,
            {t | 1 / ((m : ℝ) + 1) ≤ f t ∧ t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))} := by
          intro t ⟨ht, ht0⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
          obtain ⟨L, hL⟩ := exists_nat_ge (∑ j, |t.2 j|)
          refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨L, hm.le, ht0, fun j => ?_⟩⟩
          exact (le_abs_self _).trans ((habs t.2 j).trans hL)
        exact measure_mono_null hsub (measure_iUnion_null fun m => measure_iUnion_null fun L =>
          nonpos_iff_eq_zero.1 (h _ (by positivity) L))
      have hae : f =ᵐ[ν] 0 := by
        filter_upwards [hν0, hf0, measure_eq_zero_iff_ae_notMem.1 hnull] with t ht0 hft hn
        exact le_antisymm (not_lt.1 fun hlt => hn ⟨hlt, ht0⟩) hft
      rw [integral_congr_ae hae] at hfint
      simp at hfint
    set A : Set (K × (ι → ℝ)) := {t | η ≤ f t ∧ t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))}
      with hAdef
    have hAc : IsClosed A :=
      (isClosed_le continuous_const hfc).inter (isClosed_Icc.preimage continuous_snd)
    have hAk : IsCompact A := (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hAc
      fun t ht => ⟨mem_univ _, ht.2⟩
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAk
    have hνA : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
    set B : ℝ := (Mt + 1) / ν.real A with hBdef
    have hcostA : ∀ z : A, 0 < cost p (z : K × (ι → ℝ)).2 := fun z =>
      lt_of_lt_of_le hη z.2.1
    have hev := eventually_lt_sum_of_mem_demand_of_better (K := A × Icc (0 : ℝ) 1)
      (U := fun z => Wp ((z.1 : K × (ι → ℝ)).1, (z.2 : ℝ)))
      (hWpc.comp (((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
      (ω := fun z => (z.1 : K × (ι → ℝ)).2)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) (p := p)
      (fun z d hd hdc => by
        have hW := hcostA z.1
        rcases eq_or_lt_of_le z.2.2.1 with h0 | hs
        · obtain ⟨y, hy0, hcy, huy⟩ :=
            hfree (z.1 : K × (ι → ℝ)).1 p (fun j => hpΔ.1 j) i hpi _ hW d hd hdc
          refine ⟨y, hy0, hcy, ?_⟩
          rw [← h0, hWp0]
          exact huy
        · exact freeGoodImproves_of_stronglyMonotone (hWpt _)
            (stronglyMonotone_pert (hUt _) (hmono _) hs) p (fun j => hpΔ.1 j) i hpi _ hW d hd hdc)
      B
    obtain ⟨k, hk, hkL⟩ := ((hP.eventually hev).and (hφtop.eventually_ge_atTop L)).exists
    set n := φ k
    have hAm : MeasurableSet A := hAc.measurableSet
    have hlow : ∀ᵐ z ∂(ρ n), (Prod.fst ⁻¹' A).indicator (fun _ => B) z ≤
        ∑ j, (z : (K × (ι → ℝ)) × (ι → ℝ)).2 j := by
      filter_upwards [hdem n] with z hz
      by_cases hzA : z.1 ∈ A
      · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from hzA)]
        rw [posEndow_of_nonneg hzA.2.1] at hz
        exact (hk ⟨⟨z.1, hzA⟩, ⟨sk n, (hsk0 n).le, hsk1 n⟩⟩ z.2 hz).le
      · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' A from hzA)]
        exact Finset.sum_nonneg fun j _ => hz.1.1 j
    have hint1 : Integrable ((Prod.fst ⁻¹' A).indicator fun _ => B) (ρ n) :=
      (integrable_const B).indicator (measurable_fst hAm)
    have hint2 : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => ∑ j, z.2 j) (ρ n) :=
      integrable_finsetSum _ fun j _ => (hint' n).eval j
    have hge := integral_mono_ae hint1 hint2 hlow
    have hsubA : A ⊆ truncType ((n : ℝ) + 1) ⁻¹' A := by
      intro t ht
      have hLn : (L : ℝ) ≤ (n : ℝ) + 1 := by
        have : (L : ℝ) ≤ n := Nat.cast_le.2 hkL
        linarith
      have hmem : t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (n : ℝ) + 1) :=
        ⟨ht.2.1, fun j => (ht.2.2 j).trans hLn⟩
      show (t.1, clampEndow ((n : ℝ) + 1) t.2) ∈ A
      rw [clampEndow_of_mem_Icc hmem]
      exact ht
    have hρA : ν.real A ≤ (ρ n).real (Prod.fst ⁻¹' A) := by
      have : (ρ n).real (Prod.fst ⁻¹' A) = ν.real (truncType ((n : ℝ) + 1) ⁻¹' A) := by
        simp only [Measure.real]
        rw [← Measure.map_apply measurable_fst hAm, hmarg n,
          Measure.map_apply (continuous_truncType _).measurable hAm]
      rw [this]
      exact measureReal_mono hsubA
    rw [integral_indicator_const _ (measurable_fst hAm), smul_eq_mul] at hge
    have hBA : B * ν.real A = Mt + 1 := by rw [hBdef]; field_simp
    have hB0 : 0 ≤ B := div_nonneg (by linarith) hνA.le
    have := mul_le_mul_of_nonneg_left hρA hB0
    linarith [hsumle n]
  -- a uniform price floor along the subsequence
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
  set π : ℝ := p i₀ / 2 with hπdef
  have hπ0 : 0 < π := by have := hpos i₀; rw [hπdef]; linarith
  have hevπ : ∀ᶠ k in atTop, ∀ i, π ≤ P (φ k) i := by
    rw [eventually_all]
    intro i
    have hlt : π < p i := by have := hpos i₀; have := hi₀ i; linarith
    exact (((continuous_apply i).tendsto p).comp hP).eventually (lt_mem_nhds hlt) |>.mono
      fun k hk => hk.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevπ
  set φ' : ℕ → ℕ := fun k => φ (k + N₀) with hφ'def
  have hφ' : StrictMono φ' := fun a b hab => hφ (by omega)
  have hP' : Tendsto (fun k => P (φ' k)) atTop (𝓝 p) :=
    hP.comp (tendsto_add_atTop_nat N₀)
  have hPπ : ∀ k i, π ≤ P (φ' k) i := fun k => hN₀ _ (by omega)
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
  set Pset : Set (ι → ℝ) := priceSimplex ι ∩ {q | (fun _ => π) ≤ q} with hPset
  have hPsetc : IsClosed Pset :=
    isCompact_priceSimplex.isClosed.inter (isClosed_le continuous_const continuous_id)
  have hPsetpos : ∀ q ∈ Pset, PositivePrices q := fun q hq i => lt_of_lt_of_le hπ0 (hq.2 i)
  have hD := isClosed_demand_graph_of_nonneg (K := (K × (ι → ℝ)) × ℝ)
    (U := fun w => Wp (w.1.1, w.2))
    (hWpc.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
    (ω := fun w => posEndow w.1.2) (continuous_posEndow.comp (continuous_snd.comp continuous_fst))
    (fun w => posEndow_nonneg _) hPsetc hPsetpos
  set G : ℝ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun δ => {z | ∃ q ∈ Pset ∩ Metric.closedBall p δ,
    ∃ s ∈ Icc (0 : ℝ) δ, z.2 ∈ demand (prefOf (Wp (z.1.1, s))) q (cost q (posEndow z.1.2))}
    with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Q := (Pset ∩ Metric.closedBall p δ) ×ˢ Icc (0 : ℝ) δ with hQ
    have hQc : IsCompact Q := ((isCompact_priceSimplex.inter_right
      (isClosed_le continuous_const continuous_id)).inter_right
        Metric.isClosed_closedBall).prod isCompact_Icc
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    set H : Set (Q × ((K × (ι → ℝ)) × (ι → ℝ))) :=
      {w | ((w.1 : (ι → ℝ) × ℝ).1, ((w.2.1, (w.1 : (ι → ℝ) × ℝ).2), w.2.2)) ∈
        {z : (ι → ℝ) × ((K × (ι → ℝ)) × ℝ) × (ι → ℝ) | z.1 ∈ Pset ∧
          z.2.2 ∈ demand (prefOf (Wp (z.2.1.1.1, z.2.1.2))) z.1 (cost z.1 (posEndow z.2.1.1.2))}}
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
      exact ⟨P (θ k), ⟨⟨hPΔ _, fun i => hPπ (ψ k) i⟩, hk⟩, sk (θ k), ⟨(hsk0 _).le, hks.le⟩, hz⟩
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
      z.2 ∈ demand (prefOf (U z.1.1)) p (cost p (posEndow z.1.2)) := by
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
      z.2 ∈ demand (prefOf (U z.1.1)) p (cost p z.1.2) := by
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
    hae.mono fun z hz => walras_law (hmono z.1.1).locallyNonsatiated hz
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
  have hxe : ∀ i, ∫ z, z.2 i ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) = E i := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun j => p j * ∫ z, z.2 j ∂(ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))))
      (g := fun j => p j * E j)
      (fun j _ => mul_le_mul_of_nonneg_left (hxl j).2 (hpos j).le)
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hxl i).2 hi) (hpos i)⟩
    exact absurd hsum hlt.ne
  refine ⟨p, ρl, hpos, inferInstance, hmargl, hae, integrable_pi_iff.2 fun i => (hxl i).1, ?_⟩
  funext i
  rw [eval_integral (fun i => (hxl i).1), eval_integral hei]
  exact hxe i

/-- **Existence of an equilibrium distribution with integrable endowments**
(Hart–Hildenbrand–Kohlberg 1974, Hildenbrand 1974, §2.1) for a compact metric
family of jointly continuous, strongly monotone, not necessarily convex
utilities: the strongly monotone case of
`exists_equilibriumDistribution_of_integrable_of_monotone`. -/
theorem exists_equilibriumDistribution_of_integrable [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2)
    (hint : Integrable (fun t => t.2) ν) (hagg : ∀ i, 0 < ∫ t, t.2 i ∂ν) :
    ∃ (p : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), PositivePrices p ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1.1)) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, t.2 ∂ν :=
  exists_equilibriumDistribution_of_integrable_of_monotone hU (fun t => (hmono t).monotonePref)
    (fun t => freeGoodImproves_of_stronglyMonotone (hU.comp (Continuous.prodMk_right t))
      (hmono t)) ν hν0 hint hagg

/-! ### Witness: unbounded endowments -/

/-- Endowment `-log a` of both goods: on Lebesgue `[0,1]` this is an
exponentially distributed amount, unbounded but with mean `1`. -/
def logEndow (a : ℝ) : Fin 2 → ℝ := fun _ => -Real.log a

/-- Agent `a ∈ [0,1]` has preference type `a` (utility `uTilt a`) and endowment
`logEndow a`. -/
def logChar (a : ℝ) : unitInterval × (Fin 2 → ℝ) := (idType a, logEndow a)

theorem measurable_logChar : Measurable logChar :=
  measurable_idType.prodMk (measurable_pi_iff.2 fun _ =>
    (Real.measurable_log.neg : Measurable fun a : ℝ => -Real.log a))

theorem isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The law of characteristics of the witness economy. -/
def logLaw : Measure (unitInterval × (Fin 2 → ℝ)) := (volume.restrict (Icc (0 : ℝ) 1)).map logChar

instance isProbabilityMeasure_logLaw : IsProbabilityMeasure logLaw := by
  have := isProbabilityMeasure_volume_Icc_zero_one
  unfold logLaw; infer_instance

theorem logLaw_nonneg : ∀ᵐ t ∂logLaw, 0 ≤ t.2 := by
  rw [logLaw]
  refine (ae_map_iff measurable_logChar.aemeasurable
    (isClosed_le continuous_const continuous_snd).measurableSet).2 ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun a ha j => ?_)
  show (0 : ℝ) ≤ -Real.log a
  exact neg_nonneg.2 (Real.log_nonpos ha.1 ha.2)

theorem integrableOn_neg_log : IntegrableOn (fun a : ℝ => -Real.log a) (Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.neg

theorem integrable_logLaw : Integrable (fun t : unitInterval × (Fin 2 → ℝ) => t.2) logLaw := by
  rw [logLaw, integrable_map_measure continuous_snd.aestronglyMeasurable
    measurable_logChar.aemeasurable]
  exact integrable_pi_iff.2 fun _ => integrableOn_neg_log

theorem integral_logLaw (i : Fin 2) : ∫ t, t.2 i ∂logLaw = 1 := by
  have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) measurable_logChar.aemeasurable
    (f := fun t : unitInterval × (Fin 2 → ℝ) => t.2 i)
    ((continuous_apply i).comp continuous_snd).aestronglyMeasurable
  rw [logLaw, this]
  show ∫ a in Icc (0 : ℝ) 1, -Real.log a = 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, integral_log]
  simp

/-- **The witness endowments are unbounded**: no bound holds almost surely. -/
theorem not_ae_le_logLaw (B : ℝ) : ¬ ∀ᵐ t ∂logLaw, t.2 0 ≤ B := by
  rw [logLaw]
  intro h
  replace h := (ae_map_iff measurable_logChar.aemeasurable
    (isClosed_le ((continuous_apply 0).comp continuous_snd) continuous_const).measurableSet).1 h
  set c : ℝ := Real.exp (-(|B| + 1)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by rw [hc, Real.exp_le_one_iff]; linarith [abs_nonneg B]
  have hsub : Ioo 0 c ⊆ {a | ¬ (logChar a).2 0 ≤ B} := by
    intro a ha
    simp only [mem_ofPred_eq, logChar, logEndow, not_le]
    have : Real.log a < -(|B| + 1) := by
      rw [← Real.log_exp (-(|B| + 1)), ← hc]
      exact Real.log_lt_log ha.1 ha.2
    linarith [le_abs_self B]
  have hnull := measure_mono_null hsub (measure_eq_zero_iff_ae_notMem.2 (h.mono fun a ha hn => hn ha))
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hc1)), Real.volume_Ioo] at hnull
  simp only [sub_zero, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- **Witness**: a continuum of non-convex types `uTilt a`, `a` uniform on `[0,1]`,
each endowed with `-log a` of both goods (unbounded, `not_ae_le_logLaw`), has an
equilibrium distribution. Type and endowment are perfectly correlated here (a
one-parameter family), which the theorem allows but does not require. -/
theorem uTilt_logLaw_exists_equilibriumDistribution :
    ∃ (p : Fin 2 → ℝ) (ρ : Measure ((unitInterval × (Fin 2 → ℝ)) × (Fin 2 → ℝ))),
      PositivePrices p ∧ IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = logLaw ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (uTilt z.1.1)) p (cost p z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, t.2 ∂logLaw :=
  exists_equilibriumDistribution_of_integrable continuous_uTilt stronglyMonotone_uTilt logLaw
    logLaw_nonneg integrable_logLaw fun i => by rw [integral_logLaw]; exact one_pos

end DistExistence

end Econ
