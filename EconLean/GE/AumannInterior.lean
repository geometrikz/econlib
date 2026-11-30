/-
# Aumann's core theorem without boundary monotonicity

`GE.AumannCore` proves core ⊆ Walrasian for **strongly** monotone preferences,
which excludes Cobb–Douglas (on the boundary of the orthant more of one good
need not help). This file follows Hildenbrand (1974, Ch. 3) and drops strong
monotonicity in exchange for **individually positive endowments** `e a ≫ 0`:

* `InCore.isWalrasianEquilibrium_of_monotone`: if preferences are rational,
  continuous and only **monotone** (strictly more of every good is strictly
  better), every core allocation is Walrasian at some price `p ≥ 0`, `p ≠ 0`.
  Prices may vanish: a good nobody needs (e.g. under Leontief preferences) can
  be free.
* `InCore.isWalrasianEquilibrium_of_interior`: if moreover preferences are
  strictly monotone in the interior (`InteriorStronglyMonotone`) and every
  interior bundle beats every boundary bundle (`BoundaryWorse`, the Inada-type
  condition of Cobb–Douglas and CES with `σ < 1`), the prices are `≫ 0`.
* `inCore_iff_of_interior`: core = Walrasian allocations.
* `InCore.isWalrasianEquilibrium_of_interior_agg`, `inCore_iff_of_interior_agg`:
  under these two conditions positivity of individual endowments is not needed,
  only `∫ e ≫ 0` (zero-wealth traders own nothing and get nothing).
* Witness `cobbContinuum_inCore_iff`: Cobb–Douglas traders on `[0,1]` with
  endowments `(1 + a², 1)`.

## Proof

The supporting-price step `InCore.exists_price` only uses monotonicity (spread
a surplus `w ≫ 0` over the blocking coalition). With `p ≥ 0, p ≠ 0` and
`e a ≫ 0` every trader has positive wealth, so the cheaper-point argument makes
her bundle a demand. A trader's demand is interior (`BoundaryWorse`, a cheap
interior bundle exists), so a free good would be an affordable strict
improvement (`InteriorStronglyMonotone`).
-/
module

public import EconLean.GE.AumannCore
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

namespace Econ

variable {ι : Type*}

/-- `R` is **strictly monotone in the interior**: at an interior bundle, more of
every good and strictly more of some is strictly better. -/
def InteriorStronglyMonotone (R : (ι → ℝ) → (ι → ℝ) → Prop) : Prop :=
  ∀ x y, (∀ i, 0 < x i) → x ≤ y → x ≠ y → P R y x

/-- **Boundary condition**: every interior bundle is strictly preferred to every
bundle on the boundary of the orthant (Cobb–Douglas, CES with `σ < 1`). -/
def BoundaryWorse (R : (ι → ℝ) → (ι → ℝ) → Prop) : Prop :=
  ∀ x y, 0 ≤ x → (∃ i, x i = 0) → (∀ i, 0 < y i) → P R y x

/-- Interior strict monotonicity and the boundary condition give monotonicity. -/
theorem monotonePref_of_interior [Nonempty ι] {R : (ι → ℝ) → (ι → ℝ) → Prop}
    (h1 : InteriorStronglyMonotone R) (h2 : BoundaryWorse R) : MonotonePref R := by
  intro x y hx hxy
  by_cases hint : ∀ i, 0 < x i
  · exact h1 x y hint (fun i => (hxy i).le) fun he =>
      (hxy (Classical.arbitrary ι)).ne (congrFun he _)
  · push Not at hint
    obtain ⟨i, hi⟩ := hint
    exact h2 x y hx ⟨i, le_antisymm hi (hx i)⟩ fun j => lt_of_le_of_lt (hx j) (hxy j)

/-- Strong monotonicity implies interior strict monotonicity. -/
theorem StronglyMonotone.interiorStronglyMonotone {R : (ι → ℝ) → (ι → ℝ) → Prop}
    (h : StronglyMonotone R) : InteriorStronglyMonotone R :=
  fun x y hx hxy hne => h x y (fun i => (hx i).le) hxy hne

namespace Continuum
namespace ContinuumEconomy

open MeasureTheory Set Filter Topology Lyapunov

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype ι] {E : ContinuumEconomy Ω ι}

/-- **Core ⊆ Walrasian for monotone preferences and positive endowments**
(Hildenbrand 1974, Ch. 3). Finite nonatomic traders, almost every endowment
`≫ 0`, preferences almost surely rational, monotone and continuous (the strict
upper set of `x a` relatively open in `ℝ₊^ι`), measurability as in
`InCore.isWalrasianEquilibrium`. Then every core allocation is Walrasian at a
nonzero price `p ≥ 0`. -/
theorem InCore.isWalrasianEquilibrium_of_monotone [Nonempty ι] {x : Ω → ι → ℝ}
    (hx : E.InCore x) [IsFiniteMeasure E.μ] (hμ : Nonatomic E.μ)
    (hepos : ∀ᵐ a ∂E.μ, ∀ i, 0 < E.endow a i)
    (hrat : ∀ᵐ a ∂E.μ, Rational (E.pref a))
    (hmono : ∀ᵐ a ∂E.μ, MonotonePref (E.pref a))
    (hcont : ∀ᵐ a ∂E.μ, ∀ z, 0 ≤ z → P (E.pref a) z (x a) →
      ∀ᶠ w in 𝓝 z, 0 ≤ w → P (E.pref a) w (x a))
    (hmeas : ∀ y : Ω → ι → ℝ, AEStronglyMeasurable y E.μ →
      NullMeasurableSet {a | P (E.pref a) (y a) (x a)} E.μ) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ 0 < ∑ i, p i ∧ E.IsWalrasianEquilibrium p x := by
  classical
  have htrans : ∀ᵐ a ∂E.μ, ∀ {u v w}, E.pref a u v → E.pref a v w → E.pref a u w :=
    hrat.mono fun a h => h.trans
  obtain ⟨p, hp0, hc, hp⟩ := hx.exists_price hμ htrans hmono hmeas
  have hsupp := ae_price_support hmeas hcont hp
  have hxnn : ∀ᵐ a ∂E.μ, 0 ≤ x a := hx.1.2.1
  have hxi : Integrable x E.μ := hx.1.1
  -- budget exhaustion from below: `p · e a ≤ p · x a`
  have hge : ∀ᵐ a ∂E.μ, cost p (E.endow a) ≤ cost p (x a) := by
    filter_upwards [hsupp, hmono, hxnn] with a hs hm hx0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / ∑ i, p i
    have hδ : 0 < δ := div_pos hε hc
    have hlt : ∀ i, x a i < (x a + fun _ => δ : ι → ℝ) i := fun i => by
      simp only [Pi.add_apply]; linarith
    have := hs _ (hx0.trans fun i => (hlt i).le) (hm _ _ hx0 hlt)
    rwa [cost_add_right, cost_const_eq, div_mul_cancel₀ _ hc.ne'] at this
  have hcx : Integrable (fun a => cost p (x a)) E.μ :=
    ((costCLM p).integrable_comp hxi).congr (ae_of_all _ fun a => costCLM_apply p _)
  have hce : Integrable (fun a => cost p (E.endow a)) E.μ :=
    ((costCLM p).integrable_comp E.endow_integrable).congr
      (ae_of_all _ fun a => costCLM_apply p _)
  have hint : ∀ {f : Ω → ι → ℝ}, Integrable f E.μ →
      ∫ a, cost p (f a) ∂E.μ = cost p (∫ a, f a ∂E.μ) := by
    intro f hf
    rw [← costCLM_apply, ← (costCLM p).integral_comp_comm hf]
    simp only [costCLM_apply]
  -- hence `p · x a = p · e a` almost everywhere
  have heq : ∀ᵐ a ∂E.μ, cost p (x a) = cost p (E.endow a) := by
    have h0 : ∫ a, (cost p (x a) - cost p (E.endow a)) ∂E.μ = 0 := by
      rw [integral_sub hcx hce, hint hxi, hint E.endow_integrable, hx.1.2.2, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae
      (hge.mono fun a ha => sub_nonneg.2 ha) (hcx.sub hce)).1 h0
    filter_upwards [this] with a ha
    exact sub_eq_zero.1 ha
  -- every trader has positive wealth
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonpos fun j _ => h j) (not_le.2 hc)
  have hwpos : ∀ᵐ a ∂E.μ, 0 < cost p (E.endow a) := by
    filter_upwards [hepos] with a ha
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hp0 k) (ha k).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (ha j)⟩
  refine ⟨p, hp0, hc, hx.1, ?_⟩
  filter_upwards [heq, hxnn, hsupp, hcont, hrat, hwpos] with a heqa hx0 hs hco hr hw
  refine ⟨⟨hx0, heqa.le⟩, fun y ⟨hy0, hyc⟩ => ?_⟩
  by_contra hR
  exact not_P_of_cost_le hs hco hw hy0 hyc ⟨(hr.complete _ _).resolve_left hR, hR⟩

/-- At a demanded bundle with positive wealth and prices `p ≥ 0`, interior strict
monotonicity and the boundary condition force every good to have a positive
price. -/
theorem pos_of_mem_demand_of_interior [Nonempty ι] [DecidableEq ι]
    {R : (ι → ℝ) → (ι → ℝ) → Prop} (h1 : InteriorStronglyMonotone R) (h2 : BoundaryWorse R)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hc : 0 < ∑ i, p i) {w : ℝ} (hw : 0 < w)
    {d : ι → ℝ} (hd : d ∈ demand R p w) : ∀ i, 0 < p i := by
  -- the demanded bundle is interior
  have hdint : ∀ k, 0 < d k := by
    by_contra hb
    push Not at hb
    obtain ⟨k, hk⟩ := hb
    set c : ℝ := w / (2 * ∑ i, p i) with hcdef
    have hcpos : 0 < c := div_pos hw (by linarith)
    have hcost : cost p (fun _ => c) ≤ w := by
      rw [cost_const_eq, hcdef, div_mul_eq_mul_div, mul_div_assoc,
        div_mul_cancel_right₀ hc.ne']
      linarith
    have hP := h2 d (fun _ => c) hd.1.1 ⟨k, le_antisymm hk (hd.1.1 k)⟩ fun _ => hcpos
    exact hP.2 (hd.2 _ ⟨fun _ => hcpos.le, hcost⟩)
  intro i
  by_contra hpi
  have hpi0 : p i = 0 := le_antisymm (not_lt.1 hpi) (hp0 i)
  set y := d + Pi.single i 1
  have hle : d ≤ y := fun k => by
    simp only [y, Pi.add_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hne : d ≠ y := by
    intro h
    have := congrFun h i
    simp [y] at this
  have hcy : cost p y = cost p d := by
    rw [cost_add_right]
    simp [cost, Pi.single_apply, hpi0]
  have hP := h1 d y hdint hle hne
  exact hP.2 (hd.2 y ⟨hd.1.1.trans hle, by rw [hcy]; exact hd.1.2⟩)

/-- **Aumann's core theorem for Cobb–Douglas-type preferences** (core ⊆
Walrasian at `p ≫ 0`): finite nonatomic traders, almost every endowment `≫ 0`,
preferences almost surely rational, continuous, strictly monotone in the
interior and with interior bundles beating boundary ones. -/
theorem InCore.isWalrasianEquilibrium_of_interior [Nonempty ι] {x : Ω → ι → ℝ}
    (hx : E.InCore x) [IsFiniteMeasure E.μ] (hμ : Nonatomic E.μ)
    (hepos : ∀ᵐ a ∂E.μ, ∀ i, 0 < E.endow a i)
    (hrat : ∀ᵐ a ∂E.μ, Rational (E.pref a))
    (hism : ∀ᵐ a ∂E.μ, InteriorStronglyMonotone (E.pref a))
    (hbw : ∀ᵐ a ∂E.μ, BoundaryWorse (E.pref a))
    (hcont : ∀ᵐ a ∂E.μ, ∀ z, 0 ≤ z → P (E.pref a) z (x a) →
      ∀ᶠ w in 𝓝 z, 0 ≤ w → P (E.pref a) w (x a))
    (hmeas : ∀ y : Ω → ι → ℝ, AEStronglyMeasurable y E.μ →
      NullMeasurableSet {a | P (E.pref a) (y a) (x a)} E.μ) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ E.IsWalrasianEquilibrium p x := by
  classical
  obtain ⟨p, hp0, hc, hWE⟩ := hx.isWalrasianEquilibrium_of_monotone hμ hepos hrat
    (hism.and hbw |>.mono fun a h => monotonePref_of_interior h.1 h.2) hcont hmeas
  rcases eq_or_ne E.μ 0 with h0 | h0
  · refine ⟨fun _ => 1, fun _ => one_pos, hx.1, ?_⟩
    rw [h0]
    exact ae_zero.le (by simp)
  have : (ae E.μ).NeBot := ae_neBot.2 h0
  obtain ⟨a, hd, h1, h2, ha⟩ := (hWE.2.and (hism.and (hbw.and hepos))).exists
  have hw : 0 < cost p (E.endow a) := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
      by_contra h
      push Not at h
      exact absurd (Finset.sum_nonpos fun j _ => h j) (not_le.2 hc)
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hp0 k) (ha k).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (ha j)⟩
  exact ⟨p, pos_of_mem_demand_of_interior h1 h2 hp0 hc hw hd, hWE⟩

/-- **Aumann's core theorem for Cobb–Douglas-type preferences with only
`∫ e ≫ 0`**: no individual positivity of endowments is needed. Traders with
positive wealth at the supporting price demand their bundle (cheaper point); one
of them exists since `p · ∫ e > 0`, so `p ≫ 0` (`pos_of_mem_demand_of_interior`);
traders with zero wealth then own nothing and get nothing. -/
theorem InCore.isWalrasianEquilibrium_of_interior_agg [Nonempty ι] {x : Ω → ι → ℝ}
    (hx : E.InCore x) [IsFiniteMeasure E.μ] (hμ : Nonatomic E.μ)
    (he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i)
    (hrat : ∀ᵐ a ∂E.μ, Rational (E.pref a))
    (hism : ∀ᵐ a ∂E.μ, InteriorStronglyMonotone (E.pref a))
    (hbw : ∀ᵐ a ∂E.μ, BoundaryWorse (E.pref a))
    (hcont : ∀ᵐ a ∂E.μ, ∀ z, 0 ≤ z → P (E.pref a) z (x a) →
      ∀ᶠ w in 𝓝 z, 0 ≤ w → P (E.pref a) w (x a))
    (hmeas : ∀ y : Ω → ι → ℝ, AEStronglyMeasurable y E.μ →
      NullMeasurableSet {a | P (E.pref a) (y a) (x a)} E.μ) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ E.IsWalrasianEquilibrium p x := by
  classical
  have hmono : ∀ᵐ a ∂E.μ, MonotonePref (E.pref a) :=
    hism.and hbw |>.mono fun a h => monotonePref_of_interior h.1 h.2
  have htrans : ∀ᵐ a ∂E.μ, ∀ {u v w}, E.pref a u v → E.pref a v w → E.pref a u w :=
    hrat.mono fun a h => h.trans
  obtain ⟨p, hp0, hc, hp⟩ := hx.exists_price hμ htrans hmono hmeas
  have hsupp := ae_price_support hmeas hcont hp
  have hxnn : ∀ᵐ a ∂E.μ, 0 ≤ x a := hx.1.2.1
  have hxi : Integrable x E.μ := hx.1.1
  have hge : ∀ᵐ a ∂E.μ, cost p (E.endow a) ≤ cost p (x a) := by
    filter_upwards [hsupp, hmono, hxnn] with a hs hm hx0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / ∑ i, p i
    have hδ : 0 < δ := div_pos hε hc
    have hlt : ∀ i, x a i < (x a + fun _ => δ : ι → ℝ) i := fun i => by
      simp only [Pi.add_apply]; linarith
    have := hs _ (hx0.trans fun i => (hlt i).le) (hm _ _ hx0 hlt)
    rwa [cost_add_right, cost_const_eq, div_mul_cancel₀ _ hc.ne'] at this
  have hcx : Integrable (fun a => cost p (x a)) E.μ :=
    ((costCLM p).integrable_comp hxi).congr (ae_of_all _ fun a => costCLM_apply p _)
  have hce : Integrable (fun a => cost p (E.endow a)) E.μ :=
    ((costCLM p).integrable_comp E.endow_integrable).congr
      (ae_of_all _ fun a => costCLM_apply p _)
  have hint : ∀ {f : Ω → ι → ℝ}, Integrable f E.μ →
      ∫ a, cost p (f a) ∂E.μ = cost p (∫ a, f a ∂E.μ) := by
    intro f hf
    rw [← costCLM_apply, ← (costCLM p).integral_comp_comm hf]
    simp only [costCLM_apply]
  have heq : ∀ᵐ a ∂E.μ, cost p (x a) = cost p (E.endow a) := by
    have h0 : ∫ a, (cost p (x a) - cost p (E.endow a)) ∂E.μ = 0 := by
      rw [integral_sub hcx hce, hint hxi, hint E.endow_integrable, hx.1.2.2, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae
      (hge.mono fun a ha => sub_nonneg.2 ha) (hcx.sub hce)).1 h0
    filter_upwards [this] with a ha
    exact sub_eq_zero.1 ha
  -- traders with positive wealth demand their bundle
  have hdem : ∀ᵐ a ∂E.μ, 0 < cost p (E.endow a) →
      x a ∈ demand (E.pref a) p (cost p (E.endow a)) := by
    filter_upwards [heq, hxnn, hsupp, hcont, hrat] with a heqa hx0 hs hco hr hw
    refine ⟨⟨hx0, heqa.le⟩, fun y ⟨hy0, hyc⟩ => ?_⟩
    by_contra hR
    exact not_P_of_cost_le hs hco hw hy0 hyc ⟨(hr.complete _ _).resolve_left hR, hR⟩
  -- some positive-measure set of traders has positive wealth
  have hfreq : ∃ᵐ a ∂E.μ, 0 < cost p (E.endow a) := by
    by_contra hnot
    rw [not_frequently] at hnot
    have hle : ∫ a, cost p (E.endow a) ∂E.μ ≤ 0 :=
      integral_nonpos_of_ae (hnot.mono fun a ha => not_lt.1 ha)
    rw [hint E.endow_integrable] at hle
    obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
      by_contra h
      push Not at h
      exact absurd (Finset.sum_nonpos fun j _ => h j) (not_le.2 hc)
    have : 0 < cost p (∫ a, E.endow a ∂E.μ) :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hp0 k) (he k).le)
        ⟨j, Finset.mem_univ _, mul_pos hj (he j)⟩
    linarith
  have hpos : ∀ i, 0 < p i := by
    obtain ⟨a, ⟨hd, h1, h2⟩, hw⟩ := ((hdem.and (hism.and hbw)).and_frequently hfreq).exists
    exact pos_of_mem_demand_of_interior h1 h2 hp0 hc hw (hd hw)
  refine ⟨p, hpos, hx.1, ?_⟩
  filter_upwards [hdem, heq, hxnn, hrat] with a hd heqa hx0 hr
  rcases lt_or_ge 0 (cost p (E.endow a)) with hw | hw
  · exact hd hw
  · refine ⟨⟨hx0, heqa.le⟩, fun y ⟨hy0, hyc⟩ => ?_⟩
    have hy : y = 0 := eq_zero_of_cost_nonpos hpos hy0 (hyc.trans hw)
    have hxa : x a = 0 := eq_zero_of_cost_nonpos hpos hx0 (heqa.le.trans hw)
    rw [hy, hxa]
    exact (hr.complete 0 0).elim id id

/-- **Core equivalence for Cobb–Douglas-type preferences** with only `∫ e ≫ 0`. -/
theorem inCore_iff_of_interior_agg [Nonempty ι] [IsFiniteMeasure E.μ] (hμ : Nonatomic E.μ)
    (he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i)
    (hrat : ∀ᵐ a ∂E.μ, Rational (E.pref a))
    (hism : ∀ᵐ a ∂E.μ, InteriorStronglyMonotone (E.pref a))
    (hbw : ∀ᵐ a ∂E.μ, BoundaryWorse (E.pref a))
    (hcont : ∀ᵐ a ∂E.μ, ContinuousPref (E.pref a))
    (hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2})
    (x : Ω → ι → ℝ) :
    E.InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ E.IsWalrasianEquilibrium p x := by
  refine ⟨fun hx => hx.isWalrasianEquilibrium_of_interior_agg hμ he hrat hism hbw ?_
    (E.nullMeasurableSet_P hx.1.1.aemeasurable hR), fun ⟨_, _, h⟩ => h.inCore⟩
  filter_upwards [hrat, hcont, hx.1.2.1] with a hr hc hx0 z _ hz
  exact eventually_P_of_continuousPref hr hc hx0 hz

/-- **Core equivalence for Cobb–Douglas-type preferences**, textbook form with
continuous preferences and a jointly measurable strict preference. -/
theorem inCore_iff_of_interior [Nonempty ι] [IsFiniteMeasure E.μ] (hμ : Nonatomic E.μ)
    (hepos : ∀ᵐ a ∂E.μ, ∀ i, 0 < E.endow a i)
    (hrat : ∀ᵐ a ∂E.μ, Rational (E.pref a))
    (hism : ∀ᵐ a ∂E.μ, InteriorStronglyMonotone (E.pref a))
    (hbw : ∀ᵐ a ∂E.μ, BoundaryWorse (E.pref a))
    (hcont : ∀ᵐ a ∂E.μ, ContinuousPref (E.pref a))
    (hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2})
    (x : Ω → ι → ℝ) :
    E.InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ E.IsWalrasianEquilibrium p x := by
  refine ⟨fun hx => hx.isWalrasianEquilibrium_of_interior hμ hepos hrat hism hbw ?_
    (E.nullMeasurableSet_P hx.1.1.aemeasurable hR), fun ⟨_, _, h⟩ => h.inCore⟩
  filter_upwards [hrat, hcont, hx.1.2.1] with a hr hc hx0 z _ hz
  exact eventually_P_of_continuousPref hr hc hx0 hz

/-! ### Witness: Cobb–Douglas traders -/

theorem interiorStronglyMonotone_cobbDouglas : InteriorStronglyMonotone cobbDouglasRel := by
  intro x y hx hxy hne
  have hlt : x 0 * x 1 < y 0 * y 1 := by
    have h0 := hxy 0
    have h1 := hxy 1
    rcases (h0.lt_or_eq) with h0' | h0'
    · nlinarith [hx 0, hx 1]
    · rcases (h1.lt_or_eq) with h1' | h1'
      · rw [← h0']; exact mul_lt_mul_of_pos_left h1' (hx 0)
      · exact absurd (funext fun i => by fin_cases i <;> simp [h0', h1']) hne
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem boundaryWorse_cobbDouglas : BoundaryWorse cobbDouglasRel := by
  intro x y hx ⟨i, hi⟩ hy
  have hx0 : x 0 * x 1 = 0 := by
    fin_cases i
    · simp only [Fin.zero_eta] at hi; rw [hi, zero_mul]
    · simp only [Fin.mk_one] at hi; rw [hi, mul_zero]
  have hlt : x 0 * x 1 < y 0 * y 1 := by rw [hx0]; exact mul_pos (hy 0) (hy 1)
  exact ⟨hlt.le, not_le.2 hlt⟩

/-- Endowment of trader `a`: `(1 + a², 1)`. -/
def cobbEndow (a : ℝ) : Fin 2 → ℝ := ![1 + a ^ 2, 1]

theorem cobbEndow_pos (a : ℝ) (i : Fin 2) : 0 < cobbEndow a i := by
  fin_cases i
  · simp only [cobbEndow, Fin.zero_eta, Matrix.cons_val_zero]; positivity
  · simp [cobbEndow]

theorem continuous_cobbEndow : Continuous cobbEndow := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cobbEndow] <;> fun_prop

/-- Cobb–Douglas traders uniformly distributed on `[0,1]` with endowments
`(1 + a², 1)`. -/
def cobbContinuum : ContinuumEconomy ℝ (Fin 2) where
  μ := volume.restrict (Icc (0 : ℝ) 1)
  pref _ := cobbDouglasRel
  endow := cobbEndow
  endow_nonneg a i := (cobbEndow_pos a i).le
  endow_integrable := continuous_cobbEndow.integrableOn_Icc

theorem measurableSet_P_cobbDouglas :
    MeasurableSet {q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      P (cobbContinuum.pref q.1) q.2.1 q.2.2} := by
  have h1 : Measurable fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2.1 0 * q.2.1 1 := by
    fun_prop
  have h2 : Measurable fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2.2 0 * q.2.2 1 := by
    fun_prop
  exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl

/-- **Witness**: in `cobbContinuum` (Cobb–Douglas, not strongly monotone) an
allocation is in the core iff it is Walrasian at strictly positive prices. -/
theorem cobbContinuum_inCore_iff (x : ℝ → Fin 2 → ℝ) :
    cobbContinuum.InCore x ↔
      ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧ cobbContinuum.IsWalrasianEquilibrium p x :=
  have : IsFiniteMeasure cobbContinuum.μ :=
    (inferInstance : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)))
  inCore_iff_of_interior nonatomic_volume_Icc (ae_of_all _ fun a => cobbEndow_pos a)
    (ae_of_all _ fun _ => cobbDouglas_hypotheses.1)
    (ae_of_all _ fun _ => interiorStronglyMonotone_cobbDouglas)
    (ae_of_all _ fun _ => boundaryWorse_cobbDouglas)
    (ae_of_all _ fun _ => cobbDouglas_hypotheses.2.2.1) measurableSet_P_cobbDouglas x

/-- The Walrasian allocation of `cobbContinuum`: wealth `7 + 3a²` at prices
`(3, 4)`, half spent on each good. -/
def cobbAlloc (a : ℝ) : Fin 2 → ℝ := ![(7 + 3 * a ^ 2) / 6, (7 + 3 * a ^ 2) / 8]

theorem continuous_cobbAlloc : Continuous cobbAlloc := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cobbAlloc] <;> fun_prop

theorem cobbAlloc_mem_demand (a : ℝ) :
    cobbAlloc a ∈ demand cobbDouglasRel ![3, 4] (cost ![3, 4] (cobbEndow a)) := by
  have hw : cost ![(3 : ℝ), 4] (cobbEndow a) = 7 + 3 * a ^ 2 := by
    simp [cost, cobbEndow, Fin.sum_univ_two]; ring
  rw [hw]
  refine ⟨⟨fun i => ?_, ?_⟩, fun y ⟨hy0, hyc⟩ => ?_⟩
  · fin_cases i <;> simp [cobbAlloc] <;> positivity
  · simp [cost, cobbAlloc, Fin.sum_univ_two]; ring_nf; rfl
  · have hc : 3 * y 0 + 4 * y 1 ≤ 7 + 3 * a ^ 2 := by
      simpa [cost, Fin.sum_univ_two] using hyc
    have h0 : (0 : ℝ) ≤ y 0 := hy0 0
    have h1 : (0 : ℝ) ≤ y 1 := hy0 1
    simp only [cobbDouglasRel, prefOf, cobbAlloc, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (3 * y 0 - 4 * y 1), mul_nonneg h0 h1,
      mul_le_mul hc hc (by positivity) (by positivity)]

theorem integral_quad (c d : ℝ) : ∫ a in Icc (0 : ℝ) 1, (c + d * a ^ 2) = c + d / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const
      (((continuous_pow 2).intervalIntegrable 0 1).const_mul d),
    intervalIntegral.integral_const_mul, integral_pow]
  simp
  ring

/-- **The witness has a Walrasian equilibrium** at prices `(3, 4)`, so the core
of `cobbContinuum` is nonempty and the equivalence is not vacuous. -/
theorem cobbContinuum_isWalrasianEquilibrium :
    cobbContinuum.IsWalrasianEquilibrium ![3, 4] cobbAlloc := by
  refine ⟨⟨continuous_cobbAlloc.integrableOn_Icc, ae_of_all _ fun a => ?_, ?_⟩,
    ae_of_all _ cobbAlloc_mem_demand⟩
  · exact (cobbAlloc_mem_demand a).1.1
  · have hx : Integrable cobbAlloc cobbContinuum.μ := continuous_cobbAlloc.integrableOn_Icc
    have he : Integrable cobbEndow cobbContinuum.μ := continuous_cobbEndow.integrableOn_Icc
    change ∫ a, cobbAlloc a ∂cobbContinuum.μ = ∫ a, cobbEndow a ∂cobbContinuum.μ
    funext i
    rw [eval_integral fun j => hx.eval j, eval_integral fun j => he.eval j]
    change ∫ a in Icc (0 : ℝ) 1, cobbAlloc a i = ∫ a in Icc (0 : ℝ) 1, cobbEndow a i
    fin_cases i
    · have h1 : (fun a : ℝ => cobbAlloc a 0) = fun a => 7 / 6 + (1 / 2) * a ^ 2 := by
        funext a; simp [cobbAlloc]; ring
      have h2 : (fun a : ℝ => cobbEndow a 0) = fun a => 1 + 1 * a ^ 2 := by
        funext a; simp [cobbEndow]
      simp only [Fin.zero_eta]
      rw [h1, h2, integral_quad, integral_quad]
      norm_num
    · have h1 : (fun a : ℝ => cobbAlloc a 1) = fun a => 7 / 8 + (3 / 8) * a ^ 2 := by
        funext a; simp [cobbAlloc]; ring
      have h2 : (fun a : ℝ => cobbEndow a 1) = fun a => 1 + 0 * a ^ 2 := by
        funext a; simp [cobbEndow]
      simp only [Fin.mk_one]
      rw [h1, h2, integral_quad, integral_quad]
      norm_num

/-- Hence the core of `cobbContinuum` is nonempty. -/
theorem cobbContinuum_inCore : cobbContinuum.InCore cobbAlloc :=
  cobbContinuum_isWalrasianEquilibrium.inCore

/-- The witness preferences are not strongly monotone, so `AumannCore` does not
apply. -/
theorem cobbContinuum_not_stronglyMonotone (a : ℝ) :
    ¬ StronglyMonotone (cobbContinuum.pref a) :=
  not_stronglyMonotone_cobbDouglas

end ContinuumEconomy
end Continuum

end Econ
