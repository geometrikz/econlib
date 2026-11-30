/-
# Demand near a free good without strong monotonicity

The distributional existence proofs (`GE.DistributionalExistence`,
`GE.IntegrableEndowment`) show that prices stay away from zero because demand
explodes near a free good. They derive this from **strong** monotonicity. This
file isolates the property actually used:

* `FreeGoodImproves u`: if some good is free at prices `p ≥ 0` and wealth is
  positive, every affordable bundle is beaten by a strictly cheaper bundle.

It holds for continuous strongly monotone utilities
(`freeGoodImproves_of_stronglyMonotone`) and for continuous utilities that are
strictly monotone in the interior with interior bundles beating boundary ones
(`freeGoodImproves_of_interior`, Cobb–Douglas). Under it demand explodes near a
free good uniformly over a compact family (`eventually_lt_sum_of_mem_demand_of_better`).

Also: monotone preferences are locally nonsatiated, continuous monotone utilities
are weakly increasing, and `u + s · Σ x` is strongly monotone for `s > 0`
(`stronglyMonotone_pert`), the perturbation used to approximate monotone
economies by strongly monotone ones.
-/
module

public import EconLean.GE.DistributionalExistence
public import EconLean.GE.AumannInterior

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open Filter Topology Set Finset

variable {ι : Type*} [Fintype ι]

/-- **Desirability at a free good**: if good `i` is free at prices `p ≥ 0` and
wealth `w` is positive, every affordable bundle `d ≥ 0` is beaten by a bundle
`y ≥ 0` costing strictly less than `w`. -/
def FreeGoodImproves (u : (ι → ℝ) → ℝ) : Prop :=
  ∀ p : ι → ℝ, (∀ j, 0 ≤ p j) → ∀ i, p i = 0 → ∀ w : ℝ, 0 < w → ∀ d : ι → ℝ, 0 ≤ d →
    cost p d ≤ w → ∃ y, 0 ≤ y ∧ cost p y < w ∧ u d < u y

/-- An affordable strictly better bundle can be shrunk to a strictly cheaper one
that is still strictly better (continuity). -/
theorem exists_cheaper_better {u : (ι → ℝ) → ℝ} (hu : Continuous u) {p d d₁ : ι → ℝ} {w : ℝ}
    (hd₁ : 0 ≤ d₁) (hlt : u d < u d₁) (hc : cost p d₁ ≤ w) (hw : 0 < w) :
    ∃ y, 0 ≤ y ∧ cost p y < w ∧ u d < u y := by
  have ht : Tendsto (fun s : ℝ => u (s • d₁)) (𝓝[<] 1) (𝓝 (u d₁)) := by
    have h : Tendsto (fun s : ℝ => u (s • d₁)) (𝓝 1) (𝓝 (u ((1 : ℝ) • d₁))) :=
      (hu.comp (continuous_id.smul continuous_const)).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2⟩ :=
    ((ht.eventually (lt_mem_nhds hlt)).and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  refine ⟨s • d₁, smul_nonneg hs2.1.le hd₁, ?_, hs1⟩
  rw [cost_smul_right]
  rcases le_or_gt (cost p d₁) 0 with h | h
  · nlinarith [hs2.1]
  · nlinarith [hs2.2]

/-- Continuous strongly monotone utilities have the free-good property. -/
theorem freeGoodImproves_of_stronglyMonotone [DecidableEq ι] {u : (ι → ℝ) → ℝ}
    (hu : Continuous u) (hm : StronglyMonotone (prefOf u)) : FreeGoodImproves u := by
  intro p _ i hpi w hw d hd hdc
  set d₁ := d + Pi.single i 1 with hd₁
  have he0 : (0 : ι → ℝ) ≤ Pi.single i 1 := by
    intro j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hne : d ≠ d₁ := by
    intro h
    have := congrFun h i
    simp [hd₁] at this
  have hlt : u d < u d₁ := lt_of_not_ge (hm d d₁ hd (le_add_of_nonneg_right he0) hne).2
  refine exists_cheaper_better hu (add_nonneg hd he0) hlt ?_ hw
  rw [cost_add_right, AumannExistence.cost_single, hpi, add_zero]
  exact hdc

/-- Continuous utilities that are strictly monotone in the interior and rank
interior bundles above boundary ones (Cobb–Douglas) have the free-good
property. -/
theorem freeGoodImproves_of_interior [DecidableEq ι] {u : (ι → ℝ) → ℝ}
    (hu : Continuous u) (h1 : InteriorStronglyMonotone (prefOf u))
    (h2 : BoundaryWorse (prefOf u)) : FreeGoodImproves u := by
  intro p hp0 i hpi w hw d hd hdc
  by_cases hint : ∀ k, 0 < d k
  · set d₁ := d + Pi.single i 1 with hd₁
    have he0 : (0 : ι → ℝ) ≤ Pi.single i 1 := by
      intro j; by_cases h : j = i
      · subst h; simp
      · simp [h]
    have hne : d ≠ d₁ := by
      intro h
      have := congrFun h i
      simp [hd₁] at this
    have hlt : u d < u d₁ := lt_of_not_ge (h1 d d₁ hint (le_add_of_nonneg_right he0) hne).2
    refine exists_cheaper_better hu (add_nonneg hd he0) hlt ?_ hw
    rw [cost_add_right, AumannExistence.cost_single, hpi, add_zero]
    exact hdc
  · push Not at hint
    obtain ⟨k, hk⟩ := hint
    have hS : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ => hp0 j
    set c : ℝ := w / (2 * (∑ j, p j + 1)) with hcdef
    have hcpos : 0 < c := div_pos hw (by linarith)
    refine ⟨fun _ => c, fun _ => hcpos.le, ?_, ?_⟩
    · rw [Continuum.ContinuumEconomy.cost_const_eq]
      have : c * (∑ j, p j + 1) = w / 2 := by
        rw [hcdef]; field_simp
      nlinarith
    · exact lt_of_not_ge (h2 d (fun _ => c) hd ⟨k, le_antisymm hk (hd k)⟩ fun _ => hcpos).2

/-- Monotone preferences are locally nonsatiated. -/
theorem _root_.Econ.MonotonePref.locallyNonsatiated [Nonempty ι] {R : (ι → ℝ) → (ι → ℝ) → Prop}
    (hm : MonotonePref R) : LocallyNonsatiated R := by
  intro x hx ε hε
  set y : ι → ℝ := x + fun _ => ε / 2 with hy
  have hpos : (0 : ℝ) < ε / 2 := half_pos hε
  refine ⟨y, hx.trans fun i => by simp [hy, hpos.le], ?_, hm x y hx fun i => by simp [hy, hpos]⟩
  rw [dist_pi_lt_iff hε]
  intro i
  simp only [hy, Pi.add_apply, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
  linarith

omit [Fintype ι] in
/-- A continuous utility whose preference is monotone is weakly increasing on the
orthant. -/
theorem le_of_monotonePref {u : (ι → ℝ) → ℝ} (hu : Continuous u) (hm : MonotonePref (prefOf u))
    {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : u x ≤ u y := by
  have ht : Tendsto (fun ε : ℝ => u (y + fun _ => ε)) (𝓝[>] 0) (𝓝 (u y)) := by
    have h : Tendsto (fun ε : ℝ => u (y + fun _ => ε)) (𝓝 0) (𝓝 (u (y + fun _ => 0))) :=
      (hu.comp (continuous_const.add (continuous_pi fun _ => continuous_id))).tendsto 0
    have h0 : (y + fun _ => (0 : ℝ)) = y := by funext; simp
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  exact (hm x _ hx fun i => by simp only [Pi.add_apply]; linarith [hxy i]).1

/-- **Perturbation**: adding `s · Σ x` (`s > 0`) to a continuous monotone utility
gives a strongly monotone one. -/
theorem stronglyMonotone_pert {u : (ι → ℝ) → ℝ} (hu : Continuous u)
    (hm : MonotonePref (prefOf u)) {s : ℝ} (hs : 0 < s) :
    StronglyMonotone (prefOf fun x => u x + s * ∑ j, x j) := by
  intro x y hx hxy hne
  have h1 := le_of_monotonePref hu hm hx hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have h2 : ∑ j, x j < ∑ j, y j :=
    Finset.sum_lt_sum (fun j _ => hxy j) ⟨i, mem_univ i, lt_of_le_of_ne (hxy i) hi⟩
  have : u x + s * ∑ j, x j < u y + s * ∑ j, y j := by nlinarith
  exact ⟨this.le, not_le.2 this⟩

variable {K : Type*} [TopologicalSpace K]

/-- **Demand explodes near a free good, uniformly over a compact set of types**,
assuming only that at `p` every affordable bundle of every type is beaten by a
strictly cheaper one (`FreeGoodImproves` with positive wealth). -/
theorem eventually_lt_sum_of_mem_demand_of_better [CompactSpace K]
    {U : K → (ι → ℝ) → ℝ} (hU : Continuous (Function.uncurry U)) {ω : K → ι → ℝ}
    (hω : Continuous ω) {p : ι → ℝ}
    (hbetter : ∀ t d, 0 ≤ d → cost p d ≤ cost p (ω t) →
      ∃ y, 0 ≤ y ∧ cost p y < cost p (ω t) ∧ U t d < U t y) (B : ℝ) :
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
    by_cases hcase : cost p d₀ ≤ cost p (ω t₀)
    · obtain ⟨y, hy0, hcy, huy⟩ := hbetter t₀ d₀ hd0 hcase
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

end DistExistence

end Econ
