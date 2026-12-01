/-
# Equilibrium with a non-compact (Polish) space of types

All previous existence theorems take the preference types from a **compact**
metric space `K`. Hildenbrand (1974) allows any measurable assignment of
preferences; the law of the types is then a Borel probability measure on a
non-compact space, and the proof uses its **tightness**. This file replaces
compactness of `K` by the Polish property (complete separable metric).

## Main results

* `typeTrunc C t₀`: send types outside `C` to `t₀`.
* `exists_typeStage`: the compact-type theorem applied to the types truncated to
  a compact set `C`.
* `exists_equilibriumDistribution_of_polish`: equilibrium distributions for a
  Polish type space, jointly continuous monotone utilities with the free-good
  property, integrable (possibly unbounded) endowments with `∫ e ≫ 0`.

## Proof

The type marginal of `ν` is tight (Ulam): there are compact sets `C n`, increasing,
with mass outside `C n` below `1/(n+1)`. Stage `n` truncates the types to `C n`;
it has an equilibrium distribution by the compact theorem, with the same mean
endowment. The stage distributions are tight (types: the `C n`; bundles and
endowments: Markov), prices converge in the simplex and stay positive (demand
explodes near a free good on a compact set of types of positive mass), and the
limit is an equilibrium distribution as in `GE.IntegrableEndowment`.
-/
module

public import EconLean.GE.IntegrableEndowment
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset MeasureTheory

variable {ι : Type*}

open Classical in
/-- Truncate the type of a characteristic to the set `C`: types outside `C` are
replaced by `t₀`. -/
def typeTrunc {K : Type*} (C : Set K) (t₀ : K) (t : K × (ι → ℝ)) : K × (ι → ℝ) :=
  (Set.piecewise C id (fun _ => t₀) t.1, t.2)

theorem measurable_typeTrunc {K : Type*} [MeasurableSpace K] {C : Set K} (hC : MeasurableSet C)
    (t₀ : K) : Measurable (typeTrunc (ι := ι) C t₀) := by
  unfold typeTrunc
  exact ((measurable_id.piecewise hC measurable_const).comp measurable_fst).prodMk measurable_snd

theorem typeTrunc_mem {K : Type*} {C : Set K} {t₀ : K} (ht₀ : t₀ ∈ C) (t : K × (ι → ℝ)) :
    (typeTrunc C t₀ t).1 ∈ C := by
  classical
  unfold typeTrunc
  by_cases h : t.1 ∈ C
  · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact h
  · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact ht₀

theorem typeTrunc_of_mem {K : Type*} {C : Set K} (t₀ : K) {t : K × (ι → ℝ)} (h : t.1 ∈ C) :
    typeTrunc C t₀ t = t := by
  classical
  unfold typeTrunc
  rw [Set.piecewise_eq_of_mem _ _ _ h]
  rfl

/-- **One type-truncation stage**: the compact-type existence theorem applied to
the characteristics with types truncated to a compact set `C ∋ t₀`. -/
theorem exists_typeStage [Fintype ι] [Nonempty ι] [DecidableEq ι] {K : Type*} [MetricSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    (hfree : ∀ t, FreeGoodImproves (U t))
    (ν : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2)
    (hint : Integrable (fun t => t.2) ν) (hagg : ∀ i, 0 < ∫ t, t.2 i ∂ν)
    {C : Set K} (hC : IsCompact C) {t₀ : K} (ht₀ : t₀ ∈ C) :
    ∃ (P : ι → ℝ) (ρ : Measure ((K × (ι → ℝ)) × (ι → ℝ))), P ∈ priceSimplex ι ∧
      PositivePrices P ∧ IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν.map (typeTrunc C t₀) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1.1)) P (cost P z.1.2)) ∧
      Integrable (fun z => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, t.2 ∂ν := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  set S : K × (ι → ℝ) → C × (ι → ℝ) :=
    fun t => (⟨(typeTrunc C t₀ t).1, typeTrunc_mem ht₀ t⟩, t.2) with hSdef
  have hS : Measurable S :=
    (((measurable_typeTrunc hCm t₀).fst).subtype_mk).prodMk measurable_snd
  set ν' : Measure (C × (ι → ℝ)) := ν.map S with hν'
  have : IsProbabilityMeasure ν' := inferInstance
  have hsnd : Continuous fun t : C × (ι → ℝ) => t.2 := continuous_snd
  have hν0' : ∀ᵐ t ∂ν', 0 ≤ t.2 :=
    (ae_map_iff hS.aemeasurable (isClosed_le continuous_const hsnd).measurableSet).2 hν0
  have hint' : Integrable (fun t : C × (ι → ℝ) => t.2) ν' :=
    (integrable_map_measure hsnd.aestronglyMeasurable hS.aemeasurable).2 hint
  have hmean' : ∀ i, ∫ t, t.2 i ∂ν' = ∫ t, t.2 i ∂ν := fun i => by
    have := integral_map (μ := ν) hS.aemeasurable (f := fun t : C × (ι → ℝ) => t.2 i)
      ((continuous_apply i).comp hsnd).aestronglyMeasurable
    rw [hν', this]
  set U' : C → (ι → ℝ) → ℝ := fun z => U z.1 with hU'
  have hU'c : Continuous (Function.uncurry U') :=
    hU.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨p, ρ', hp, hρ', hmarg, hdem, hi, hmean⟩ :=
    exists_equilibriumDistribution_of_integrable_of_monotone hU'c (fun z => hmono z.1)
      (fun z => hfree z.1) ν' hν0' hint' fun i => by rw [hmean' i]; exact hagg i
  obtain ⟨q, hqΔ, hqpos, hq⟩ := exists_mem_priceSimplex_demand_eq hp
  set g : (C × (ι → ℝ)) × (ι → ℝ) → (K × (ι → ℝ)) × (ι → ℝ) :=
    fun z => (((z.1.1 : K), z.1.2), z.2) with hgdef
  have hg : MeasurableEmbedding g :=
    ((MeasurableEmbedding.subtype_coe hCm).prodMap MeasurableEmbedding.id).prodMap
      MeasurableEmbedding.id
  refine ⟨q, ρ'.map g, hqΔ, hqpos, inferInstance, ?_, ?_,
    ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg.measurable]
    have hj : Measurable fun t : C × (ι → ℝ) => ((t.1 : K), t.2) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have : (Prod.fst ∘ g) = (fun t : C × (ι → ℝ) => ((t.1 : K), t.2)) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hj measurable_fst, hmarg, hν', Measure.map_map hj hS]
    rfl
  · rw [hg.ae_map_iff]
    filter_upwards [hdem] with z hz
    rw [hq]
    exact hz
  · rw [hg.integrable_map_iff]
    exact hi
  · rw [hg.integral_map]
    rw [hmean]
    funext i
    rw [eval_integral (fun i => hint'.eval i), eval_integral (fun i => hint.eval i), hmean' i]

/-- **Existence of an equilibrium distribution with a Polish type space**
(Hildenbrand 1974, §2.1; Hart–Hildenbrand–Kohlberg 1974). Types range over a
complete separable metric space `K` (not necessarily compact) with jointly
continuous utilities `U t`, each monotone with the free-good property (strongly
monotone or Cobb–Douglas-type), not necessarily convex. For every Borel
probability law `ν` of characteristics `(t, e)` with `e ≥ 0` a.s., integrable
(possibly unbounded) and `∫ e ≫ 0`, there are `p ≫ 0` and `ρ` with
characteristic marginal `ν`, `ρ`-a.e. bundle in the demand of its type at `p`
with wealth `p · e`, and mean bundle equal to mean endowment. -/
theorem exists_equilibriumDistribution_of_polish [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {K : Type*} [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U))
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
  -- tightness of the type marginal: compact sets `C n`
  have hKne : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · have := measure_univ (μ := ν)
      rw [Set.univ_eq_empty_iff.2 (by infer_instance), measure_empty] at this
      exact absurd this zero_ne_one
    · exact h
  obtain ⟨t₀⟩ := hKne
  set νK : Measure K := ν.map Prod.fst with hνK
  have : IsProbabilityMeasure νK := inferInstance
  have hKn : ∀ n : ℕ, ∃ Kn : Set K, IsCompact (closure Kn) ∧
      νK Knᶜ < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    exists_isCompact_closure_measure_compl_lt νK _ (ENNReal.ofReal_pos.2 (by positivity))
  choose Kn hKnc hKnm using hKn
  set C : ℕ → Set K := fun n => insert t₀ (⋃ m ∈ Finset.range (n + 1), closure (Kn m)) with hCdef
  have hCc : ∀ n, IsCompact (C n) := fun n =>
    (Finset.range (n + 1)).isCompact_biUnion (fun m _ => hKnc m) |>.insert t₀
  have hCm : ∀ n, MeasurableSet (C n) := fun n => (hCc n).isClosed.measurableSet
  have ht₀ : ∀ n, t₀ ∈ C n := fun n => mem_insert _ _
  have hCmono : Monotone C := by
    intro a b hab t ht
    rcases ht with ht | ht
    · exact Or.inl ht
    · refine Or.inr ?_
      simp only [mem_iUnion, Finset.mem_range] at ht ⊢
      obtain ⟨m, hm, hmt⟩ := ht
      exact ⟨m, by omega, hmt⟩
  have hKnC : ∀ n, closure (Kn n) ⊆ C n := fun n t ht =>
    Or.inr (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), ht⟩)
  have hνC : ∀ n, ν.real {t | t.1 ∉ C n} ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ν {t : K × (ι → ℝ) | t.1 ∉ C n} = νK (C n)ᶜ := by
      rw [hνK, Measure.map_apply measurable_fst (hCm n).compl]
      rfl
    have h2 : νK (C n)ᶜ ≤ νK (Kn n)ᶜ :=
      measure_mono (compl_subset_compl.2 (subset_closure.trans (hKnC n)))
    have h3 := (h2.trans (hKnm n).le)
    rw [← h1] at h3
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hνCnull : ν {t : K × (ι → ℝ) | ∀ n, t.1 ∉ C n} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have hsub : {t : K × (ι → ℝ) | ∀ n, t.1 ∉ C n} ⊆ {t | t.1 ∉ C n} := fun t ht => ht n
    have h1 : ν {t : K × (ι → ℝ) | t.1 ∉ C n} = νK (C n)ᶜ := by
      rw [hνK, Measure.map_apply measurable_fst (hCm n).compl]
      rfl
    calc ν {t : K × (ι → ℝ) | ∀ n, t.1 ∉ C n} ≤ ν {t | t.1 ∉ C n} := measure_mono hsub
      _ = νK (C n)ᶜ := h1
      _ ≤ νK (Kn n)ᶜ := measure_mono (compl_subset_compl.2 (subset_closure.trans (hKnC n)))
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (hKnm n).le
      _ ≤ (n : ENNReal)⁻¹ := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0; simp
          · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div,
              ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
            exact ENNReal.inv_le_inv.2 le_self_add
      _ ≤ 0 + ε := by rw [zero_add]; exact hn.le
  choose P ρ hPΔ hPpos hprob hmarg hdem hint' hmean using fun k : ℕ =>
    exists_typeStage hU hmono hfree ν hν0 hint hagg (hCc k) (ht₀ k)
  have hmeanj : ∀ k j, ∫ z, z.2 j ∂(ρ k) = E j := by
    intro k j
    rw [← eval_integral (fun i => (hint' k).eval i), hmean k, eval_integral hei]
  have hx0 : ∀ k, ∀ᵐ z ∂(ρ k), 0 ≤ z.2 := fun k => (hdem k).mono fun z hz => hz.1.1
  have hsumle : ∀ k, ∫ z, ∑ j, z.2 j ∂(ρ k) ≤ Mt := by
    intro k
    rw [integral_finsetSum _ fun j _ => (hint' k).eval j]
    exact Finset.sum_le_sum fun j _ => by rw [hmeanj]
  have hρ0 : ∀ k, ∀ᵐ z ∂(ρ k), 0 ≤ z.1.2 := by
    intro k
    refine ae_of_ae_map (f := Prod.fst) (μ := ρ k) measurable_fst.aemeasurable (p := fun t : K × (ι → ℝ) => 0 ≤ t.2) ?_
    rw [hmarg k]
    exact (ae_map_iff (measurable_typeTrunc (hCm k) t₀).aemeasurable
      (isClosed_le continuous_const continuous_snd).measurableSet).2 hν0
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
        0 < ν {t | t.1 ∈ C L ∧ η ≤ f t ∧ t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))} := by
      by_contra h
      push Not at h
      have hnull : ν {t | 0 < f t ∧ 0 ≤ t.2 ∧ ∃ n, t.1 ∈ C n} = 0 := by
        have hsub : {t : K × (ι → ℝ) | 0 < f t ∧ 0 ≤ t.2 ∧ ∃ n, t.1 ∈ C n} ⊆ ⋃ m : ℕ, ⋃ L : ℕ,
            {t | t.1 ∈ C L ∧ 1 / ((m : ℝ) + 1) ≤ f t ∧
              t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))} := by
          intro t ⟨ht, ht0, n, hn⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
          obtain ⟨L, hL⟩ := exists_nat_ge (∑ j, |t.2 j|)
          refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨max L n, hCmono (le_max_right L n) hn, hm.le, ht0,
            fun j => ?_⟩⟩
          have : (L : ℝ) ≤ ((max L n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left L n)
          exact (le_abs_self _).trans ((habs t.2 j).trans (hL.trans this))
        exact measure_mono_null hsub (measure_iUnion_null fun m => measure_iUnion_null fun L =>
          nonpos_iff_eq_zero.1 (h _ (by positivity) L))
      have hae : f =ᵐ[ν] 0 := by
        filter_upwards [hν0, hf0, measure_eq_zero_iff_ae_notMem.1 hnull,
          measure_eq_zero_iff_ae_notMem.1 hνCnull] with t ht0 hft hn hC
        push Not at hC
        exact le_antisymm (not_lt.1 fun hlt => hn ⟨hlt, ht0, hC⟩) hft
      rw [integral_congr_ae hae] at hfint
      simp at hfint
    set A : Set (K × (ι → ℝ)) :=
      {t | t.1 ∈ C L ∧ η ≤ f t ∧ t.2 ∈ Icc (0 : ι → ℝ) (fun _ => (L : ℝ))} with hAdef
    have hAc : IsClosed A :=
      ((hCc L).isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const hfc).inter (isClosed_Icc.preimage continuous_snd))
    have hAk : IsCompact A := ((hCc L).prod isCompact_Icc).of_isClosed_subset hAc
      fun t ht => ⟨ht.1, ht.2.2⟩
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAk
    have hνA : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
    set B : ℝ := (Mt + 1) / ν.real A with hBdef
    have hcostA : ∀ z : A, 0 < cost p (z : K × (ι → ℝ)).2 := fun z =>
      lt_of_lt_of_le hη z.2.2.1
    have hev := eventually_lt_sum_of_mem_demand_of_better (K := A)
      (U := fun z => U (z : K × (ι → ℝ)).1)
      (hU.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))
      (ω := fun z => (z : K × (ι → ℝ)).2) (continuous_snd.comp continuous_subtype_val) (p := p)
      (fun z d hd hdc => hfree (z : K × (ι → ℝ)).1 p (fun j => hpΔ.1 j) i hpi _ (hcostA z) d hd hdc)
      B
    obtain ⟨k, hk, hkL⟩ := ((hP.eventually hev).and (hφtop.eventually_ge_atTop L)).exists
    set n := φ k
    have hAm : MeasurableSet A := hAc.measurableSet
    have hlow : ∀ᵐ z ∂(ρ n), (Prod.fst ⁻¹' A).indicator (fun _ => B) z ≤
        ∑ j, (z : (K × (ι → ℝ)) × (ι → ℝ)).2 j := by
      filter_upwards [hdem n] with z hz
      by_cases hzA : z.1 ∈ A
      · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from hzA)]
        exact (hk ⟨z.1, hzA⟩ z.2 hz).le
      · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' A from hzA)]
        exact Finset.sum_nonneg fun j _ => hz.1.1 j
    have hint1 : Integrable ((Prod.fst ⁻¹' A).indicator fun _ => B) (ρ n) :=
      (integrable_const B).indicator (measurable_fst hAm)
    have hint2 : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => ∑ j, z.2 j) (ρ n) :=
      integrable_finsetSum _ fun j _ => (hint' n).eval j
    have hge := integral_mono_ae hint1 hint2 hlow
    have hsubA : A ⊆ typeTrunc (C n) t₀ ⁻¹' A := by
      intro t ht
      show typeTrunc (C n) t₀ t ∈ A
      rw [typeTrunc_of_mem t₀ (hCmono hkL ht.1)]
      exact ht
    have hρA : ν.real A ≤ (ρ n).real (Prod.fst ⁻¹' A) := by
      have : (ρ n).real (Prod.fst ⁻¹' A) = ν.real (typeTrunc (C n) t₀ ⁻¹' A) := by
        simp only [Measure.real]
        rw [← Measure.map_apply measurable_fst hAm, hmarg n,
          Measure.map_apply (measurable_typeTrunc (hCm n) t₀) hAm]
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
          (measurable_typeTrunc (hCm k) t₀).aemeasurable]
        exact integrable_finsetSum _ fun j _ => (hei j).abs
      exact this.comp_measurable measurable_fst
    have hI2 : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => ∑ j, |z.2 j|) (ρ k) :=
      integrable_finsetSum _ fun j _ => ((hint' k).eval j).abs
    refine ⟨hI1.add hI2, ?_⟩
    have hfst1 : ∫ z, ∑ j, |z.1.2 j| ∂(ρ k) = ∫ t, ∑ j, |t.2 j| ∂ν := by
      have h1 := integral_map (μ := ρ k) measurable_fst.aemeasurable
        (f := fun t : K × (ι → ℝ) => ∑ j, |t.2 j|) hF.aestronglyMeasurable
      have h2 := integral_map (μ := ν) (measurable_typeTrunc (hCm k) t₀).aemeasurable
        (f := fun t : K × (ι → ℝ) => ∑ j, |t.2 j|) hF.aestronglyMeasurable
      rw [← h1, hmarg k, h2]
      rfl
    rw [hVdef, integral_add hI1 hI2, hfst1]
    have h1 : ∫ t, ∑ j, |t.2 j| ∂ν ≤ Mt := by
      rw [integral_congr_ae (hν0.mono fun t ht => show ∑ j, |t.2 j| = ∑ j, t.2 j from
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (ht j)),
        integral_finsetSum _ fun j _ => hei j]
    have h2 : ∫ z, ∑ j, |z.2 j| ∂(ρ k) ≤ Mt := by
      rw [integral_congr_ae ((hx0 k).mono fun z hz => show ∑ j, |z.2 j| = ∑ j, z.2 j from
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (hz j))]
      exact hsumle k
    linarith
  set Rn : ℕ → ℝ := fun n => (2 * Mt + 1) * ((n : ℝ) + 1) with hRn
  set Cn : ℕ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun n => {z | z.1.1 ∈ C n ∧ V z ≤ Rn n}
    with hCn
  have hCnc : ∀ n, IsCompact (Cn n) := by
    intro n
    refine (((hCc n).prod (isCompact_closedBall (0 : ι → ℝ) (Rn n))).prod
      (isCompact_closedBall (0 : ι → ℝ) (Rn n))).of_isClosed_subset
      (((hCc n).isClosed.preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_le hVc continuous_const)) fun z hz => ?_
    have hR0 : 0 ≤ Rn n := by simp only [hRn]; positivity
    have hs1 : ∑ j, |z.1.2 j| ≤ Rn n := by
      have := hz.2; simp only [hVdef] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (z.2 j)]
    have hs2 : ∑ j, |z.2 j| ≤ Rn n := by
      have := hz.2; simp only [hVdef] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (z.1.2 j)]
    refine ⟨⟨hz.1, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      exact fun j => by rw [Real.norm_eq_abs]; exact (habs _ j).trans hs1
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      exact fun j => by rw [Real.norm_eq_abs]; exact (habs _ j).trans hs2
  have hCnm : Monotone Cn := fun a b hab z hz => by
    refine ⟨hCmono hab hz.1, hz.2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
    exact add_le_add_left (Nat.cast_le.2 hab) 1
  set u : ℕ → NNReal := fun n => (2 * (1 / ((n : ℝ) + 1))).toNNReal with hudef
  have hu : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have := (continuous_real_toNNReal.tendsto 0).comp h
    simpa [hudef, Function.comp_def] using this
  have hmass : ∀ k n, (ρ k).real (Cn n)ᶜ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    intro k n
    have hR : 0 < Rn n := by simp only [hRn]; positivity
    have hsub : (Cn n)ᶜ ⊆
        {z : (K × (ι → ℝ)) × (ι → ℝ) | z.1.1 ∉ C n} ∪ {z | Rn n ≤ V z} := fun z hz => by
      simp only [hCn, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hz
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr h.le
    have hT : (ρ k).real {z : (K × (ι → ℝ)) × (ι → ℝ) | z.1.1 ∉ C n} ≤ 1 / ((n : ℝ) + 1) := by
      have hms : MeasurableSet {t : K × (ι → ℝ) | t.1 ∉ C n} :=
        (hCm n).compl.preimage measurable_fst
      have heq : (ρ k).real {z : (K × (ι → ℝ)) × (ι → ℝ) | z.1.1 ∉ C n} =
          ν.real (typeTrunc (C k) t₀ ⁻¹' {t | t.1 ∉ C n}) := by
        simp only [Measure.real]
        rw [show {z : (K × (ι → ℝ)) × (ι → ℝ) | z.1.1 ∉ C n} =
            Prod.fst ⁻¹' {t : K × (ι → ℝ) | t.1 ∉ C n} from rfl,
          ← Measure.map_apply measurable_fst hms, hmarg k,
          Measure.map_apply (measurable_typeTrunc (hCm k) t₀) hms]
      rw [heq]
      refine (measureReal_mono fun t ht => ?_).trans (hνC n)
      intro htC
      apply ht
      by_cases hk : t.1 ∈ C k
      · show (typeTrunc (C k) t₀ t).1 ∈ C n
        rw [typeTrunc_of_mem t₀ hk]
        exact htC
      · show (typeTrunc (C k) t₀ t).1 ∈ C n
        have : (typeTrunc (C k) t₀ t).1 = t₀ := by
          classical
          simp [typeTrunc, Set.piecewise, hk]
        rw [this]
        exact ht₀ n
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV0) (hVint k).1 (Rn n)
    have hV2 : (ρ k).real {z | Rn n ≤ V z} ≤ 1 / ((n : ℝ) + 1) := by
      have h2 : Rn n * (ρ k).real {z | Rn n ≤ V z} ≤ 2 * Mt := hM.trans (hVint k).2
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h3 : Rn n * (ρ k).real {z | Rn n ≤ V z} =
          (2 * Mt + 1) * ((ρ k).real {z | Rn n ≤ V z} * ((n : ℝ) + 1)) := by
        simp only [hRn]; ring
      by_contra hgt
      push Not at hgt
      nlinarith [mul_lt_mul_of_pos_left hgt (by linarith : (0 : ℝ) < 2 * Mt + 1)]
    calc (ρ k).real (Cn n)ᶜ ≤ (ρ k).real
          ({z : (K × (ι → ℝ)) × (ι → ℝ) | z.1.1 ∉ C n} ∪ {z | Rn n ≤ V z}) :=
          measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add hT hV2
      _ = 2 * (1 / ((n : ℝ) + 1)) := by ring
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
      ⟨ν.map (typeTrunc (C (θ k)) t₀), inferInstance⟩ with hνk
    have hνlim : Tendsto νk atTop (𝓝 νP) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro F
      have heq : ∀ k, ∫ t, F t ∂(νk k : Measure (K × (ι → ℝ))) =
          ∫ t, F (typeTrunc (C (θ k)) t₀ t) ∂ν := fun k =>
        integral_map (measurable_typeTrunc (hCm _) t₀).aemeasurable
          F.continuous.aestronglyMeasurable
      simp only [heq]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
        (fun k => (F.continuous.measurable.comp
          (measurable_typeTrunc (hCm _) t₀)).aestronglyMeasurable)
        (integrable_const _) (fun k => Eventually.of_forall fun t => F.norm_coe_le_norm _) ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνCnull] with t ht
      simp only [not_forall, not_not] at ht
      obtain ⟨L, hL⟩ := ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hθtop.eventually_ge_atTop L] with k hk
      show F t = F (typeTrunc (C (θ k)) t₀ t)
      rw [typeTrunc_of_mem t₀ (hCmono hk hL)]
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
  have hD := isClosed_demand_graph_of_nonneg (K := K × (ι → ℝ)) (U := fun t => U t.1)
    (hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (ω := fun t => posEndow t.2) (continuous_posEndow.comp continuous_snd)
    (fun t => posEndow_nonneg _) hPsetc hPsetpos
  set G : ℝ → Set ((K × (ι → ℝ)) × (ι → ℝ)) := fun δ => {z | ∃ q ∈ Pset ∩ Metric.closedBall p δ,
    z.2 ∈ demand (prefOf (U z.1.1)) q (cost q (posEndow z.1.2))} with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Q := Pset ∩ Metric.closedBall p δ with hQ
    have hQc : IsCompact Q := isCompact_priceSimplex.inter_right
      (isClosed_le continuous_const continuous_id) |>.inter_right Metric.isClosed_closedBall
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    set H : Set (Q × ((K × (ι → ℝ)) × (ι → ℝ))) := {w | ((w.1 : ι → ℝ), w.2.1, w.2.2) ∈
      {z : (ι → ℝ) × (K × (ι → ℝ)) × (ι → ℝ) |
        z.1 ∈ Pset ∧ z.2.2 ∈ demand (prefOf (U z.2.1.1)) z.1 (cost z.1 (posEndow z.2.1.2))}}
      with hH
    have hHc : IsClosed H := by
      have c2 : Continuous fun w : Q × ((K × (ι → ℝ)) × (ι → ℝ)) =>
          ((w.1 : ι → ℝ), w.2.1, w.2.2) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
      exact hD.preimage c2
    have hGH : G δ = Prod.snd '' H := by
      ext z
      constructor
      · rintro ⟨q, hq, hdem⟩
        exact ⟨(⟨q, hq⟩, z), ⟨hq.1, hdem⟩, rfl⟩
      · rintro ⟨⟨⟨q, hq⟩, z'⟩, ⟨-, hdem⟩, rfl⟩
        exact ⟨q, hq, hdem⟩
    rw [hGH]
    exact isClosedMap_snd_of_compactSpace H hHc
  have hGfull : ∀ δ > 0, (ρl : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ)ᶜ = 0 := by
    intro δ hδ
    have hev : ∀ᶠ k in atTop, (ρP (ψ k) : Measure ((K × (ι → ℝ)) × (ι → ℝ))) (G δ) = 1 := by
      filter_upwards [hPθ (Metric.closedBall_mem_nhds p hδ)] with k hk
      rw [← prob_compl_eq_zero_iff (hGc δ).measurableSet]
      refine measure_eq_zero_iff_ae_notMem.2
        (((hdem (θ k)).and (hρ0 (θ k))).mono fun z hz hc => hc ?_)
      refine ⟨P (θ k), ⟨⟨hPΔ _, fun i => hPπ (ψ k) i⟩, hk⟩, ?_⟩
      rw [posEndow_of_nonneg hz.2]
      exact hz.1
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
    choose q hq hdemz using hz
    have hlim0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hqp : Tendsto q atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hq m).2) hlim0
    have hmem := hD.mem_of_tendsto (hqp.prodMk_nhds (tendsto_const_nhds (x := (z.1, z.2))))
      (Eventually.of_forall fun m => ⟨(hq m).1, hdemz m⟩)
    exact hmem.2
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
      _ ≤ E i := by rw [hmeanj]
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


end DistExistence

end Econ
