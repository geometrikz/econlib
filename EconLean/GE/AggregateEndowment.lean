/-
# Equilibrium distributions when only the mean endowment is positive

`GE/DistributionalExistence.lean` proves existence of an equilibrium
distribution when **every** type's endowment is strictly positive. Aumann (1966)
and Hildenbrand (1974, ch. 2) only need the **mean** endowment `∫ ω dν ≫ 0`:
individual traders may own nothing of some goods (or nothing at all).

## Main result

* `exists_equilibriumDistribution_of_integral_pos`: types in a compact metric
  space, jointly continuous strongly monotone (not necessarily convex)
  utilities, continuous endowments `ω t ≥ 0` with `∫ ω dν ≫ 0`. Then there is a
  price `p ≫ 0` and an equilibrium distribution: type marginal `ν`, almost
  every pair a demand pair at `p`, mean demand equal to mean endowment.

## Proof

Perturb: type `t` at level `s = 1/(k+1)` gets endowment `ω t + s · 1 ≫ 0`
(`pertEndow`), so `exists_equilibriumDistribution` gives `(P k, ρ k)` with
`P k` in the simplex (`exists_mem_priceSimplex_demand_eq`). A subsequence of
prices converges to `p`.

* `p ≫ 0`: otherwise good `i` is free at `p`. Since `∫ p · ω dν = p · ∫ ω > 0`,
  a closed set `A` of types with `p · ω t ≥ η > 0` has positive mass. Demand
  explodes near `p` uniformly over the compact set `A × [0,1]` of perturbed
  types with positive wealth (`eventually_lt_sum_of_mem_demand_of_cost_pos`),
  so the mean total demand would exceed any bound, contradicting that it equals
  the mean perturbed endowment.
* Then prices stay above a floor, demanded bundles lie in a box, and Prokhorov,
  weak convergence of the mean and the portmanteau theorem conclude as in the
  positive case. The perturbation level is a coordinate of the demand graph,
  which stays closed at zero wealth (`isClosed_demand_graph_of_nonneg`).

## Witness

`uTilt_endowOneT_exists_equilibriumDistribution`: types `t ∈ [0,1]` uniformly
distributed, utility `x₀² + x₁² + t x₀`, endowment `(1, t)`. Type `0` owns none
of good `1` (`not_positivePrices_endowOneT_zero`), so
`exists_equilibriumDistribution` does not apply; the mean `(1, 1/2)` is positive
(`integral_endowOneT_pos`).

## Scope

Still stronger than Aumann (1966) in that the type space is compact metric,
utilities are jointly continuous in the type and endowments continuous in the
type, and every type is strongly monotone.
-/
module

public import EconLean.GE.DistributionalExistence

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- Endowment of the perturbed type `(t, s)`: `ω t + s · 1`. -/
def pertEndow {K : Type*} (ω : K → ι → ℝ) (z : K × unitInterval) : ι → ℝ :=
  ω z.1 + fun _ => (z.2 : ℝ)

omit [Fintype ι] in
theorem continuous_pertEndow {K : Type*} [TopologicalSpace K] {ω : K → ι → ℝ}
    (hω : Continuous ω) : Continuous (pertEndow ω) := by
  unfold pertEndow
  exact (hω.comp continuous_fst).add
    (continuous_pi fun _ => continuous_subtype_val.comp continuous_snd)

omit [Fintype ι] in
theorem pertEndow_nonneg {K : Type*} {ω : K → ι → ℝ} (hω0 : ∀ t, 0 ≤ ω t) (z : K × unitInterval) :
    0 ≤ pertEndow ω z := fun i => add_nonneg (hω0 z.1 i) z.2.2.1

omit [Fintype ι] in
theorem pertEndow_zero {K : Type*} (ω : K → ι → ℝ) (t : K) : pertEndow ω (t, 0) = ω t := by
  ext i; simp [pertEndow]

/-- Normalizing prices into the simplex leaves demand at endowment wealth
unchanged. -/
theorem exists_mem_priceSimplex_demand_eq [Nonempty ι] {p : ι → ℝ} (hp : PositivePrices p) :
    ∃ q ∈ priceSimplex ι, PositivePrices q ∧ ∀ (R : (ι → ℝ) → (ι → ℝ) → Prop) (v : ι → ℝ),
      demand R q (cost q v) = demand R p (cost p v) := by
  have hs : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) univ_nonempty
  refine ⟨(∑ i, p i)⁻¹ • p, ⟨fun i => ?_, ?_⟩, fun i => ?_, fun R v => demand_smul
    (inv_pos.2 hs) p v⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonneg (inv_pos.2 hs).le (hp i).le
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hs) (hp i)

/-- **Existence of an equilibrium distribution with only the mean endowment
positive** (Aumann 1966; Hildenbrand 1974, ch. 2). -/
theorem exists_equilibriumDistribution_of_integral_pos [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t)
    (ν : Measure K) [IsProbabilityMeasure ν] (hagg : ∀ i, 0 < ∫ t, ω t i ∂ν) :
    ∃ (p : ι → ℝ) (ρ : Measure (K × (ι → ℝ))), PositivePrices p ∧ IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1))) ∧
      Integrable (fun z : K × (ι → ℝ) => z.2) ρ ∧ ∫ z, z.2 ∂ρ = ∫ t, ω t ∂ν := by
  classical
  -- perturbation levels `s k = 1/(k+1)`
  have hs01 : ∀ k : ℕ, (1 : ℝ) / (k + 1) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  set s : ℕ → unitInterval := fun k => ⟨1 / (k + 1), hs01 k⟩ with hsdef
  have hspos : ∀ k, (0 : ℝ) < s k := fun k => by simp only [hsdef]; positivity
  set U2 : K × unitInterval → (ι → ℝ) → ℝ := fun z => U z.1 with hU2
  have hU2c : Continuous (Function.uncurry U2) :=
    hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hω2c := continuous_pertEndow (ι := ι) hω
  have hωk : ∀ k t, PositivePrices (pertEndow ω (t, s k)) := fun k t i =>
    add_pos_of_nonneg_of_pos (hω0 t i) (hspos k)
  -- equilibrium distributions of the perturbed economies, prices in the simplex
  have hstage : ∀ k, ∃ (P : ι → ℝ) (ρ : Measure (K × (ι → ℝ))), P ∈ priceSimplex ι ∧
      PositivePrices P ∧ IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1)) P (cost P (pertEndow ω (z.1, s k)))) ∧
      Integrable (fun z : K × (ι → ℝ) => z.2) ρ ∧
      ∫ z, z.2 ∂ρ = ∫ t, pertEndow ω (t, s k) ∂ν := by
    intro k
    obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ := exists_equilibriumDistribution hU hmono
      ((hω2c.comp (continuous_id.prodMk continuous_const) : Continuous fun t =>
        pertEndow ω (t, s k))) (hωk k) ν
    obtain ⟨q, hqΔ, hqpos, hq⟩ := exists_mem_priceSimplex_demand_eq hp
    exact ⟨q, ρ, hqΔ, hqpos, hρ, hm, hd.mono fun z hz => by rw [hq]; exact hz, hi, he⟩
  choose P ρ hPΔ hPpos hprob hmarg hdem hint hmean using hstage
  -- integrability of the endowment coordinates
  have hωint : ∀ j, Integrable (fun t => ω t j) ν := fun j => by
    obtain ⟨C, hC⟩ := (isCompact_range ((continuous_apply j).comp hω)).isBounded.exists_norm_le
    exact Integrable.of_bound ((continuous_apply j).comp hω).aestronglyMeasurable C
      (Eventually.of_forall fun t => hC _ ⟨t, rfl⟩)
  have hmeanj : ∀ k j, ∫ z, z.2 j ∂(ρ k) = ∫ t, ω t j ∂ν + s k := by
    intro k j
    have h1 : ∫ z, z.2 j ∂(ρ k) = (∫ z, z.2 ∂(ρ k)) j :=
      (eval_integral (fun i => (hint k).eval i) j).symm
    have hpi : ∀ i, Integrable (fun t => pertEndow ω (t, s k) i) ν := fun i =>
      (hωint i).add (integrable_const _)
    rw [h1, hmean k, eval_integral hpi j]
    simp only [pertEndow, Pi.add_apply]
    rw [integral_add (hωint j) (integrable_const _), integral_const]
    simp
  set M : ℝ := ∑ j, ∫ t, ω t j ∂ν + Fintype.card ι with hMdef
  have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun j _ => (hagg j).le) (by positivity)
  have hsumle : ∀ k, ∫ z, ∑ j, z.2 j ∂(ρ k) ≤ M := by
    intro k
    rw [integral_finsetSum _ fun j _ => (hint k).eval j]
    simp only [hmeanj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (s k : ℝ) ≤ 1 := (s k).2.2
    have hc : (0 : ℝ) ≤ Fintype.card ι := by positivity
    nlinarith
  -- a convergent subsequence of prices
  obtain ⟨p, hpΔ, φ, hφ, hP⟩ := isCompact_priceSimplex.tendsto_subseq hPΔ
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- the limit price is strictly positive
  have hpos : PositivePrices p := by
    intro i
    by_contra hle
    have hpi : p i = 0 := le_antisymm (not_lt.1 hle) (hpΔ.1 i)
    set f : K → ℝ := fun t => cost p (ω t) with hfdef
    have hfc : Continuous f := by
      simp only [hfdef, cost]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hω)
    have hf0 : ∀ t, 0 ≤ f t := fun t =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hpΔ.1 j) (hω0 t j)
    have hfint : 0 < ∫ t, f t ∂ν := by
      have : ∫ t, f t ∂ν = ∑ j, p j * ∫ t, ω t j ∂ν := by
        simp only [hfdef, cost]
        rw [integral_finsetSum _ fun j _ => (hωint j).const_mul (p j)]
        simp only [integral_const_mul]
      rw [this]
      obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
        by_contra h
        push Not at h
        have := hpΔ.2
        have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
        linarith
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hpΔ.1 j) (hagg j).le)
        ⟨j, mem_univ j, mul_pos hj (hagg j)⟩
    obtain ⟨η, hη, hA⟩ : ∃ η > 0, 0 < ν {t | η ≤ f t} := by
      by_contra h
      push Not at h
      have hnull : ν {t | 0 < f t} = 0 := by
        have hsub : {t | 0 < f t} ⊆ ⋃ m : ℕ, {t | 1 / ((m : ℝ) + 1) ≤ f t} := by
          intro t ht
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < f t from ht)
          exact mem_iUnion.2 ⟨m, hm.le⟩
        exact measure_mono_null hsub (measure_iUnion_null fun m =>
          nonpos_iff_eq_zero.1 (h _ (by positivity)))
      have hae : f =ᵐ[ν] 0 := (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun t ht =>
        le_antisymm (not_lt.1 ht) (hf0 t)
      rw [integral_congr_ae hae] at hfint
      simp at hfint
    set A : Set K := {t | η ≤ f t} with hAdef
    have hAc : IsClosed A := isClosed_le continuous_const hfc
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
    have hνA : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
    set B : ℝ := (M + 1) / ν.real A with hBdef
    have hB0 : 0 ≤ B := div_nonneg (by linarith) hνA.le
    have hcostA : ∀ z : A × unitInterval, 0 < cost p (pertEndow ω (z.1.1, z.2)) := by
      intro z
      refine lt_of_lt_of_le (lt_of_lt_of_le hη z.1.2) ?_
      simp only [hfdef, cost, pertEndow, Pi.add_apply]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right z.2.2.1) (hpΔ.1 j)
    have hev := eventually_lt_sum_of_mem_demand_of_cost_pos (K := A × unitInterval)
      (U := fun z => U z.1.1) (hU.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
      (fun z => hmono z.1.1) (ω := fun z => pertEndow ω (z.1.1, z.2))
      (hω2c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      hcostA hpi B
    obtain ⟨k, hk⟩ := (hP.eventually hev).exists
    set n := φ k
    have hlow : ∀ᵐ z ∂(ρ n), A.indicator (fun _ => B) z.1 ≤ ∑ j, z.2 j := by
      filter_upwards [hdem n] with z hz
      by_cases hzA : z.1 ∈ A
      · rw [indicator_of_mem hzA]
        exact (hk (⟨z.1, hzA⟩, s n) z.2 hz).le
      · rw [indicator_of_notMem hzA]
        exact Finset.sum_nonneg fun j _ => hz.1.1 j
    have hAm : MeasurableSet A := hAc.measurableSet
    have hint1 : Integrable (fun z : K × (ι → ℝ) => A.indicator (fun _ => B) z.1) (ρ n) := by
      have := (integrable_const (μ := ρ n) B).indicator (measurable_fst hAm)
      refine this.congr (Eventually.of_forall fun z => ?_)
      by_cases hzA : z.1 ∈ A
      · simp [indicator_of_mem, hzA]
      · simp [indicator_of_notMem, hzA]
    have hint2 : Integrable (fun z : K × (ι → ℝ) => ∑ j, z.2 j) (ρ n) :=
      integrable_finsetSum _ fun j _ => (hint n).eval j
    have hge := integral_mono_ae hint1 hint2 hlow
    have hval : ∫ z, A.indicator (fun _ => B) z.1 ∂(ρ n) = M + 1 := by
      have : (fun z : K × (ι → ℝ) => A.indicator (fun _ => B) z.1) =
          (Prod.fst ⁻¹' A).indicator fun _ => B := by
        funext z
        by_cases hzA : z.1 ∈ A
        · simp [indicator_of_mem, hzA]
        · simp [indicator_of_notMem, hzA]
      rw [this, integral_indicator_const _ (measurable_fst hAm), smul_eq_mul]
      have hρA : (ρ n).real (Prod.fst ⁻¹' A) = ν.real A := by
        simp only [Measure.real]
        rw [← Measure.map_apply measurable_fst hAm, hmarg n]
      rw [hρA, hBdef]
      field_simp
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
  -- demanded bundles lie in a box
  have hsc : Continuous fun t => ∑ i, ω t i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp hω
  have hKne : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · have := measure_univ (μ := ν)
      rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
      exact absurd this zero_ne_one
    · exact h
  obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hsc.continuousOn
  set W : ℝ := ∑ i, ω t₁ i + Fintype.card ι with hWdef
  set R : ℝ := W / π with hRdef
  have hR0 : 0 ≤ R := div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hω0 t₁ i)
    (by positivity)) hπ0.le
  set Kbox : Set (K × (ι → ℝ)) := Set.univ ×ˢ Icc (0 : ι → ℝ) (fun _ => R) with hKbox
  have hKboxc : IsCompact Kbox := isCompact_univ.prod isCompact_Icc
  have hboxk : ∀ k, ρ (φ' k) Kboxᶜ = 0 := by
    intro k
    refine measure_eq_zero_iff_ae_notMem.2 ((hdem (φ' k)).mono fun z hz hc => hc ?_)
    refine ⟨mem_univ _, hz.1.1, fun j => ?_⟩
    set q := P (φ' k)
    have h1 : q j * z.2 j ≤ cost q z.2 :=
      Finset.single_le_sum (f := fun m => q m * z.2 m)
        (fun m _ => mul_nonneg ((hPΔ _).1 m) (hz.1.1 m)) (mem_univ j)
    have h2 : cost q (pertEndow ω (z.1, s (φ' k))) ≤ W := by
      have : ∀ m, q m * pertEndow ω (z.1, s (φ' k)) m ≤ ω z.1 m + 1 := fun m => by
        have hq1 := le_one_of_mem_priceSimplex (hPΔ (φ' k)) m
        have hq0 := (hPΔ (φ' k)).1 m
        have hv0 := pertEndow_nonneg hω0 (z.1, s (φ' k)) m
        have hv : pertEndow ω (z.1, s (φ' k)) m ≤ ω z.1 m + 1 := by
          simp only [pertEndow, Pi.add_apply]
          linarith [(s (φ' k)).2.2]
        exact (mul_le_of_le_one_left hv0 hq1).trans hv
      calc cost q _ ≤ ∑ m, (ω z.1 m + 1) := Finset.sum_le_sum fun m _ => this m
        _ = ∑ m, ω z.1 m + Fintype.card ι := by
          rw [Finset.sum_add_distrib]; simp
        _ ≤ W := by
          have : ∑ i, ω z.1 i ≤ ∑ i, ω t₁ i := ht₁ (mem_univ z.1)
          linarith
    have h3 : π * z.2 j ≤ q j * z.2 j := mul_le_mul_of_nonneg_right (hPπ k j) (hz.1.1 j)
    show z.2 j ≤ W / π
    rw [le_div_iff₀ hπ0]
    linarith [hz.1.2]
  -- Prokhorov
  set ρP : ℕ → ProbabilityMeasure (K × (ι → ℝ)) := fun k => ⟨ρ (φ' k), hprob _⟩ with hρP
  set Cρ : Set (ProbabilityMeasure (K × (ι → ℝ))) := {μ | ∀ _n : ℕ, μ Kboxᶜ ≤ (0 : NNReal)}
    with hCρ
  have hCρc : IsCompact Cρ :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ => 0)
      (K := fun _ => Kbox) tendsto_const_nhds (fun _ => hKboxc) (Or.inr monotone_const)
  have hρPC : ∀ k, ρP k ∈ Cρ := fun k _ => by
    simp [hρP, hboxk k]
  obtain ⟨ρl, hρC, ψ, hψ, hρ⟩ := hCρc.tendsto_subseq hρPC
  set θ : ℕ → ℕ := fun k => φ' (ψ k) with hθdef
  have hθtop : Tendsto θ atTop atTop := (hφ'.comp hψ).tendsto_atTop
  have hPθ : Tendsto (fun k => P (θ k)) atTop (𝓝 p) := hP'.comp hψ.tendsto_atTop
  have hsθ : Tendsto (fun k => (s (θ k) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hθtop
  have hρlbox : (ρl : Measure (K × (ι → ℝ))) Kboxᶜ = 0 :=
    (ProbabilityMeasure.null_iff_toMeasure_null ρl _).1 (nonpos_iff_eq_zero.1 (hρC 0))
  -- type marginal
  have hmargl : (ρl : Measure (K × (ι → ℝ))).map Prod.fst = ν := by
    set νP : ProbabilityMeasure K := ⟨ν, inferInstance⟩
    have hT := ((ProbabilityMeasure.continuous_map (Ω := K × (ι → ℝ)) continuous_fst).tendsto
      ρl).comp hρ
    have hconst : ∀ k, (ρP (ψ k)).map Prod.fst = νP := fun k => by
      apply Subtype.ext
      exact hmarg _
    have hT' : Tendsto (fun _ : ℕ => νP) atTop (𝓝 (ρl.map Prod.fst)) := by
      refine hT.congr fun k => ?_
      exact hconst k
    have := tendsto_nhds_unique tendsto_const_nhds hT'
    have h2 := congrArg (fun μ : ProbabilityMeasure K => (μ : Measure K)) this
    simp only [ProbabilityMeasure.toMeasure_map] at h2
    exact h2.symm
  -- the mean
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
    have h2 : Tendsto (fun k => ∫ z, f i z ∂(ρP (ψ k) : Measure (K × (ι → ℝ)))) atTop
        (𝓝 (∫ t, ω t i ∂ν)) := by
      have := (tendsto_const_nhds (x := ∫ t, ω t i ∂ν)).add hsθ
      rw [add_zero] at this
      refine this.congr fun k => ?_
      show ∫ t, ω t i ∂ν + s (θ k) = _
      rw [← hmeanj (θ k) i]
      exact (integral_congr_ae (hcongr _ (hboxk (ψ k)))).symm
    exact tendsto_nhds_unique h1 h2
  -- the support
  set Pset : Set (ι → ℝ) := priceSimplex ι ∩ {q | (fun _ => π) ≤ q} with hPset
  have hPsetc : IsClosed Pset :=
    isCompact_priceSimplex.isClosed.inter (isClosed_le continuous_const continuous_id)
  have hPsetpos : ∀ q ∈ Pset, PositivePrices q := fun q hq i => lt_of_lt_of_le hπ0 (hq.2 i)
  have hD := isClosed_demand_graph_of_nonneg hU2c hω2c (pertEndow_nonneg hω0) hPsetc hPsetpos
  set G : ℝ → Set (K × (ι → ℝ)) := fun δ => {z | ∃ q ∈ Pset ∩ Metric.closedBall p δ,
    ∃ r : unitInterval, (r : ℝ) ≤ δ ∧
      z.2 ∈ demand (prefOf (U z.1)) q (cost q (pertEndow ω (z.1, r)))} with hGdef
  have hGc : ∀ δ, IsClosed (G δ) := by
    intro δ
    set Q := Pset ∩ Metric.closedBall p δ with hQ
    have hQc : IsCompact Q := isCompact_priceSimplex.inter_right
      (isClosed_le continuous_const continuous_id) |>.inter_right Metric.isClosed_closedBall
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    set H : Set ((Q × unitInterval) × (K × (ι → ℝ))) := {w | (w.1.2 : ℝ) ≤ δ ∧
      ((w.1.1 : ι → ℝ), (w.2.1, w.1.2), w.2.2) ∈ {z : (ι → ℝ) × (K × unitInterval) × (ι → ℝ) |
        z.1 ∈ Pset ∧ z.2.2 ∈ demand (prefOf (U2 z.2.1)) z.1 (cost z.1 (pertEndow ω z.2.1))}}
      with hH
    have hHc : IsClosed H := by
      have c1 : Continuous fun w : (Q × unitInterval) × (K × (ι → ℝ)) => (w.1.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      have c2 : Continuous fun w : (Q × unitInterval) × (K × (ι → ℝ)) =>
          ((w.1.1 : ι → ℝ), (w.2.1, w.1.2), w.2.2) :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd))
      exact (isClosed_le c1 continuous_const).inter (hD.preimage c2)
    have hGH : G δ = Prod.snd '' H := by
      ext z
      constructor
      · rintro ⟨q, hq, r, hr, hdem⟩
        exact ⟨((⟨q, hq⟩, r), z), ⟨hr, hq.1, hdem⟩, rfl⟩
      · rintro ⟨⟨⟨⟨q, hq⟩, r⟩, z'⟩, ⟨hr, -, hdem⟩, rfl⟩
        exact ⟨q, hq, r, hr, hdem⟩
    rw [hGH]
    exact isClosedMap_snd_of_compactSpace H hHc
  have hGfull : ∀ δ > 0, (ρl : Measure (K × (ι → ℝ))) (G δ)ᶜ = 0 := by
    intro δ hδ
    have hev : ∀ᶠ k in atTop, (ρP (ψ k) : Measure (K × (ι → ℝ))) (G δ) = 1 := by
      filter_upwards [hPθ (Metric.closedBall_mem_nhds p hδ),
        hsθ.eventually (gt_mem_nhds hδ)] with k hk hks
      rw [← prob_compl_eq_zero_iff (hGc δ).measurableSet]
      refine measure_eq_zero_iff_ae_notMem.2 ((hdem (θ k)).mono fun z hz hc => hc ?_)
      exact ⟨P (θ k), ⟨⟨hPΔ _, fun i => hPπ (ψ k) i⟩, hk⟩, s (θ k), hks.le, hz⟩
    have hls : (atTop.limsup fun k => (ρP (ψ k) : Measure (K × (ι → ℝ))) (G δ)) ≤
        (ρl : Measure (K × (ι → ℝ))) (G δ) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ (hGc δ)
    have hls1 : (atTop.limsup fun k => (ρP (ψ k) : Measure (K × (ι → ℝ))) (G δ)) = 1 := by
      rw [Filter.limsup_congr hev, limsup_const]
    rw [hls1] at hls
    have h1 : (ρl : Measure (K × (ι → ℝ))) (G δ) = 1 := le_antisymm prob_le_one hls
    exact (prob_compl_eq_zero_iff (hGc δ).measurableSet).2 h1
  have hεpos : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  have hae : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))),
      z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1)) := by
    have hall : ∀ᵐ z ∂(ρl : Measure (K × (ι → ℝ))), ∀ m : ℕ, z ∈ G (1 / (m + 1)) :=
      ae_all_iff.2 fun m => (measure_eq_zero_iff_ae_notMem.1 (hGfull _ (hεpos m))).mono
        fun z hz => not_not.1 hz
    filter_upwards [hall] with z hz
    choose q hq r hr hdemz using hz
    have hlim0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hqp : Tendsto q atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hq m).2) hlim0
    have hr0 : Tendsto r atTop (𝓝 (0 : unitInterval)) := by
      rw [tendsto_subtype_rng]
      exact squeeze_zero (fun m => (r m).2.1) hr hlim0
    have hmem := hD.mem_of_tendsto
      (hqp.prodMk_nhds ((tendsto_const_nhds (x := z.1)).prodMk_nhds hr0 |>.prodMk_nhds
        tendsto_const_nhds))
      (Eventually.of_forall fun m => ⟨(hq m).1, hdemz m⟩)
    have h := hmem.2
    rw [pertEndow_zero] at h
    exact h
  refine ⟨p, ρl, hpos, inferInstance, hmargl, hae,
    integrable_pi_iff.2 fun i => (hmeanl i).1, ?_⟩
  funext i
  rw [eval_integral (fun i => (hmeanl i).1), eval_integral hωint]
  exact (hmeanl i).2

/-! ### Witness: some traders own only one good -/

/-- Endowment `(1, t)` of type `t ∈ [0,1]`: type `0` owns no good `1`. -/
def endowOneT (t : unitInterval) : Fin 2 → ℝ := ![1, (t : ℝ)]

theorem continuous_endowOneT : Continuous endowOneT := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp [endowOneT]; exact continuous_const
  · simp [endowOneT]; exact continuous_subtype_val

theorem endowOneT_nonneg (t : unitInterval) : 0 ≤ endowOneT t := by
  intro i; fin_cases i
  · simp [endowOneT]
  · simp [endowOneT]; exact t.2.1

/-- Type `0` does **not** have a strictly positive endowment, so
`exists_equilibriumDistribution` does not apply. -/
theorem not_positivePrices_endowOneT_zero : ¬ PositivePrices (endowOneT 0) := fun h => by
  have := h 1
  simp [endowOneT] at this

/-- The mean endowment is strictly positive. -/
theorem integral_endowOneT_pos (i : Fin 2) : 0 < ∫ t, endowOneT t i ∂(volume : Measure unitInterval) := by
  fin_cases i
  · simp [endowOneT]
  · simp only [endowOneT, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hint : Integrable (fun t : unitInterval => (t : ℝ)) volume :=
      Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2)
    rw [integral_pos_iff_support_of_nonneg (fun t => t.2.1) hint]
    have hsupp : Function.support (fun t : unitInterval => (t : ℝ)) = {0}ᶜ := by
      ext t
      simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff, ne_eq]
      exact not_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
    rw [hsupp, prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton]
    simp

open Continuum.ContinuumEconomy in
/-- **Witness.** Types `t ∈ [0,1]` uniformly distributed, non-convex utility
`x₀² + x₁² + t x₀`, endowment `(1, t)` (type `0` owns none of good `1`): an
equilibrium distribution exists. -/
theorem uTilt_endowOneT_exists_equilibriumDistribution :
    ∃ (p : Fin 2 → ℝ) (ρ : Measure (unitInterval × (Fin 2 → ℝ))), PositivePrices p ∧
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = (volume : Measure unitInterval) ∧
      (∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (uTilt z.1)) p (cost p (endowOneT z.1))) ∧
      Integrable (fun z : unitInterval × (Fin 2 → ℝ) => z.2) ρ ∧
      ∫ z, z.2 ∂ρ = ∫ t, endowOneT t ∂(volume : Measure unitInterval) :=
  exists_equilibriumDistribution_of_integral_pos continuous_uTilt stronglyMonotone_uTilt
    continuous_endowOneT endowOneT_nonneg volume integral_endowOneT_pos

end DistExistence

end Econ
