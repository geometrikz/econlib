/-
# Schmeidler (1969): equilibrium with incomplete preferences

Schmeidler (1969) extends Aumann's existence theorem to preferences that need
not be complete. This file proves a weaker, representation-based version: the
utility that orders each trader's strict preference is assumed, not derived. With an incomplete preference, a consumer's choice is a
**maximal** affordable bundle (nothing affordable is strictly better), not a
best one. This file

* defines maximal-element demand `maxDemand` and the corresponding
  equilibrium `IsMaxEquilibrium`; for complete preferences nothing changes
  (`demand_subset_maxDemand`, `maxDemand_eq_demand`);
* proves that such equilibria are in the core (`IsMaxEquilibrium.inCore`), with
  blocking by strict preference;
* proves existence (`prefEconomy_exists_maxEquilibrium`) when each trader's
  strict preference is contained in the strict order of a continuous, strongly
  monotone utility `u_a` with `a ↦ u_a` measurable (a measurable strictly
  order-preserving utility). This forces each strict preference to be acyclic,
  so it does not cover the cyclic, non-transitive preferences of Mas-Colell
  (1974). Deriving such utilities (Peleg 1970 for strict partial orders, Levin
  1983 for continuous preorders, plus monotonicity and measurability in `a`) is
  not formalized here; `GE.PelegUtility` derives them under a spaciousness
  condition;
* instantiates it for Bewley's multi-utility (unanimity) preferences
  `x ≿ₐ y ⟺ ∀ k, v_{a,k}(y) ≤ v_{a,k}(x)` (`bewleyEconomy_exists_maxEquilibrium`),
  with a witness that is genuinely incomplete. Its strict part (`≥` in every
  `k`, `>` in some) is larger than Bewley's strict unanimity (`>` in every `k`),
  so maximality here is the stronger requirement.

Nothing is assumed about `≿ₐ` beyond the hypothesis on its strict part; for
degenerate relations (e.g. equality) every affordable bundle is maximal.

The proof is the completion argument: an equilibrium for the complete
preferences `prefOf u_a` is a maximal-element equilibrium for `≿ₐ`.
-/
module

public import EconLean.GE.AumannMeasurable

@[expose] public section

noncomputable section

namespace Econ

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

section MaxDemand

variable {ι : Type*} [Fintype ι]

/-- **Maximal-element demand**: affordable bundles with no strictly better
affordable bundle. -/
def maxDemand (R : (ι → ℝ) → (ι → ℝ) → Prop) (p : ι → ℝ) (w : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ budgetSet p w ∧ ∀ y ∈ budgetSet p w, ¬ P R y x}

theorem demand_subset_maxDemand (R : (ι → ℝ) → (ι → ℝ) → Prop) (p : ι → ℝ) (w : ℝ) :
    demand R p w ⊆ maxDemand R p w :=
  fun _ hx => ⟨hx.1, fun y hy hP => hP.2 (hx.2 y hy)⟩

/-- For complete preferences maximal and best affordable bundles coincide. -/
theorem maxDemand_eq_demand {R : (ι → ℝ) → (ι → ℝ) → Prop} (hc : ∀ x y, R x y ∨ R y x)
    (p : ι → ℝ) (w : ℝ) : maxDemand R p w = demand R p w := by
  refine subset_antisymm (fun x hx => ⟨hx.1, fun y hy => ?_⟩) (demand_subset_maxDemand R p w)
  by_contra hxy
  exact hx.2 y hy ⟨(hc x y).resolve_left hxy, hxy⟩

theorem cost_gt_of_mem_maxDemand {R : (ι → ℝ) → (ι → ℝ) → Prop} {p : ι → ℝ} {w : ℝ}
    {x y : ι → ℝ} (hx : x ∈ maxDemand R p w) (hy : 0 ≤ y) (hyx : P R y x) : w < cost p y := by
  by_contra hle
  exact hx.2 y ⟨hy, not_lt.1 hle⟩ hyx

end MaxDemand

namespace Continuum.ContinuumEconomy

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (E : ContinuumEconomy Ω ι)

/-- **Equilibrium with incomplete preferences** (Schmeidler 1969): `x` is
feasible and almost every trader's bundle is maximal in her budget set. -/
def IsMaxEquilibrium (p : ι → ℝ) (x : Ω → ι → ℝ) : Prop :=
  E.Feasible x ∧ ∀ᵐ a ∂E.μ, x a ∈ maxDemand (E.pref a) p (cost p (E.endow a))

theorem IsWalrasianEquilibrium.isMaxEquilibrium {p : ι → ℝ} {x : Ω → ι → ℝ}
    (h : E.IsWalrasianEquilibrium p x) : E.IsMaxEquilibrium p x :=
  ⟨h.1, h.2.mono fun _ ha => demand_subset_maxDemand _ _ _ ha⟩

/-- **Equilibria with incomplete preferences are in the core** (blocking by
strict preference). -/
theorem IsMaxEquilibrium.inCore {E : ContinuumEconomy Ω ι} {p : ι → ℝ} {x : Ω → ι → ℝ}
    (h : E.IsMaxEquilibrium p x) : E.InCore x := by
  refine ⟨h.1, fun S ⟨hS, hSpos, y, hyint, hy, hsum⟩ => ?_⟩
  have heint : IntegrableOn E.endow S E.μ := E.endow_integrable.integrableOn
  have hgt : ∀ᵐ a ∂E.μ.restrict S, 0 < cost p (y a) - cost p (E.endow a) := by
    rw [ae_restrict_iff' hS]
    filter_upwards [h.2, hy] with a hxa hya haS
    obtain ⟨hy0, hyP⟩ := hya haS
    exact sub_pos.2 (cost_gt_of_mem_maxDemand hxa hy0 hyP)
  have hfint : Integrable (fun a => cost p (y a) - cost p (E.endow a)) (E.μ.restrict S) := by
    refine Integrable.sub ?_ ?_
    · simpa only [costCLM_apply] using (costCLM p).integrable_comp hyint
    · simpa only [costCLM_apply] using (costCLM p).integrable_comp heint
  have hpos : 0 < ∫ a in S, (cost p (y a) - cost p (E.endow a)) ∂E.μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hgt.mono fun a ha => ha.le) hfint]
    have hsupp : (univ : Set Ω) ≤ᵐ[E.μ.restrict S]
        Function.support fun a => cost p (y a) - cost p (E.endow a) :=
      hgt.mono fun a ha _ => ne_of_gt ha
    calc (0 : ENNReal) < E.μ.restrict S univ := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hSpos
      _ ≤ _ := measure_mono_ae hsupp
  rw [integral_sub ((costCLM p).integrable_comp hyint |>.congr (by simp [costCLM_apply]))
    ((costCLM p).integrable_comp heint |>.congr (by simp [costCLM_apply])),
    ← E.cost_setIntegral p hyint, ← E.cost_setIntegral p heint, hsum, sub_self] at hpos
  exact lt_irrefl _ hpos

end Continuum.ContinuumEconomy

namespace DistExistence

variable {ι : Type*} [Fintype ι]

/-- **Schmeidler (1969), existence via a strictly order-preserving utility.** On
a finite nonatomic population, trader `a` has a preference `≿ₐ`, possibly
incomplete and not necessarily transitive (but with acyclic strict part, as
the hypothesis forces), whose strict part on the orthant is contained in that
of a continuous, strongly monotone utility `u a`
(`y ≻ₐ x ⟹ u_a(x) < u_a(y)` for `x, y ≥ 0`), with `a ↦ u a` measurable; the
endowment `e a ≥ 0` is measurable and integrable with `∫ e ≫ 0`. Then there is
an equilibrium with incomplete preferences at prices `p ≫ 0`, and it is in the
core. -/
theorem prefEconomy_exists_maxEquilibrium [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    {u : Ω → C(ι → ℝ, ℝ)} (hu : Measurable u) (hsm : ∀ a, StronglyMonotone (prefOf (u a)))
    (hRu : ∀ a x y, 0 ≤ x → 0 ≤ y → P (R a) y x → u a x < u a y)
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    ∃ p x, PositivePrices p ∧ (prefEconomy μ R he0 hei).IsMaxEquilibrium p x ∧
      (prefEconomy μ R he0 hei).InCore x := by
  obtain ⟨⟨p, x, hp, hx⟩, -⟩ := utilEconomy_core hμ hu hsm he he0 hei hagg
  have hmax : (prefEconomy μ R he0 hei).IsMaxEquilibrium p x := by
    refine ⟨hx.1, hx.2.mono fun a ha => ⟨ha.1, fun y hy hP => ?_⟩⟩
    have h1 := hRu a (x a) y ha.1.1 hy.1 hP
    have h2 : u a y ≤ u a (x a) := ha.2 y hy
    exact absurd h2 (not_le.2 h1)
  exact ⟨p, x, hp, hmax, hmax.inCore⟩

/-! ### Bewley's multi-utility preferences -/

/-- **Unanimity (Bewley) preference** of finitely many utilities:
`x ≿ y ⟺ v_k(y) ≤ v_k(x)` for every `k`. Incomplete in general. Its strict part
`P` (weakly better in every `k`, strictly in some) contains Bewley's strict
unanimity. -/
def unanimity {κ : Type*} (v : κ → (ι → ℝ) → ℝ) (x y : ι → ℝ) : Prop := ∀ k, v k y ≤ v k x

omit [Fintype ι] in
/-- The strict unanimity order lies inside the strict order of the sum. -/
theorem sum_lt_of_unanimity {κ : Type*} [Fintype κ] {v : κ → (ι → ℝ) → ℝ} {x y : ι → ℝ}
    (h : P (unanimity v) y x) : ∑ k, v k x < ∑ k, v k y := by
  obtain ⟨h1, h2⟩ := h
  simp only [unanimity, not_forall, not_le] at h2
  obtain ⟨k, hk⟩ := h2
  exact Finset.sum_lt_sum (fun j _ => h1 j) ⟨k, Finset.mem_univ k, hk⟩

omit [Fintype ι] in
/-- Sums of strongly monotone utilities are strongly monotone. -/
theorem stronglyMonotone_sum {κ : Type*} [Fintype κ] [Nonempty κ] {v : κ → (ι → ℝ) → ℝ}
    (hv : ∀ k, StronglyMonotone (prefOf (v k))) :
    StronglyMonotone (prefOf fun x => ∑ k, v k x) := by
  intro x y hx hxy hne
  have hlt : ∀ k, v k x < v k y := fun k => by
    have := hv k x y hx hxy hne
    simp only [P, prefOf, not_le] at this
    exact this.2
  have : ∑ k, v k x < ∑ k, v k y :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hlt k
  exact ⟨this.le, not_le.2 this⟩

/-- **Schmeidler (1969) for Bewley preferences.** Trader `a` has the unanimity
preference of finitely many continuous, strongly monotone utilities `v a k`,
each measurable in `a`. With measurable, integrable endowments `e ≥ 0` and
`∫ e ≫ 0` on a finite nonatomic population, there is an equilibrium with
incomplete preferences at `p ≫ 0`, and it is in the core. -/
theorem bewleyEconomy_exists_maxEquilibrium [Nonempty ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {v : Ω → κ → C(ι → ℝ, ℝ)} (hv : ∀ k, Measurable fun a => v a k)
    (hsm : ∀ a k, StronglyMonotone (prefOf (v a k)))
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    ∃ p x, PositivePrices p ∧
      (prefEconomy μ (fun a => unanimity fun k => v a k) he0 hei).IsMaxEquilibrium p x ∧
      (prefEconomy μ (fun a => unanimity fun k => v a k) he0 hei).InCore x := by
  set u : Ω → C(ι → ℝ, ℝ) := fun a => ∑ k, v a k with hu
  have hue : ∀ a x, u a x = ∑ k, v a k x := fun a x => by
    simp [hu, ContinuousMap.sum_apply]
  have hum : Measurable u := measurable_continuousMap_of_eval fun x => by
    simp_rw [hue]
    exact Finset.measurable_sum _ fun k _ => (ContinuousMap.measurable_eval x).comp (hv k)
  have husm : ∀ a, StronglyMonotone (prefOf (u a)) := fun a => by
    have : (u a : (ι → ℝ) → ℝ) = fun x => ∑ k, v a k x := funext (hue a)
    rw [this]
    exact stronglyMonotone_sum fun k => hsm a k
  refine prefEconomy_exists_maxEquilibrium hμ hum husm (fun a x y _ _ hP => ?_) he he0 hei hagg
  rw [hue, hue]
  exact sum_lt_of_unanimity hP

/-! ### Witness: genuinely incomplete preferences -/

/-- Trader `a`'s first utility `(2 + t) x₀ + x₁`, `t = jumpType a`. -/
def bwV0 (a : ℝ) : C(Fin 2 → ℝ, ℝ) :=
  ⟨fun x => (2 + (jumpType a : ℝ)) * x 0 + x 1, by fun_prop⟩

/-- The second utility `x₀ + 2 x₁`. -/
def bwV1 : C(Fin 2 → ℝ, ℝ) := ⟨fun x => x 0 + 2 * x 1, by fun_prop⟩

/-- Trader `a`'s utilities. -/
def bwV (a : ℝ) : Fin 2 → C(Fin 2 → ℝ, ℝ) := ![bwV0 a, bwV1]

theorem stronglyMonotone_lin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StronglyMonotone (prefOf fun x : Fin 2 → ℝ => α * x 0 + β * x 1) := by
  intro x y _ hxy hne
  have hlt : α * x 0 + β * x 1 < α * y 0 + β * y 1 := by
    by_cases h0 : x 0 < y 0
    · nlinarith [hxy 1]
    · have he0 : x 0 = y 0 := le_antisymm (hxy 0) (not_lt.1 h0)
      have h1 : x 1 < y 1 := by
        refine lt_of_le_of_ne (hxy 1) fun he1 => hne (funext fun i => ?_)
        fin_cases i
        · exact he0
        · exact he1
      rw [he0]; nlinarith
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem stronglyMonotone_bwV (a : ℝ) (k : Fin 2) : StronglyMonotone (prefOf (bwV a k)) := by
  fin_cases k
  · have h : (bwV a 0 : (Fin 2 → ℝ) → ℝ) = fun x => (2 + (jumpType a : ℝ)) * x 0 + 1 * x 1 := by
      funext x; simp [bwV, bwV0]
    simp only [Fin.zero_eta]
    rw [h]
    exact stronglyMonotone_lin (by linarith [(jumpType a).2.1]) one_pos
  · have h : (bwV a 1 : (Fin 2 → ℝ) → ℝ) = fun x => 1 * x 0 + 2 * x 1 := by
      funext x; simp [bwV, bwV1]
    simp only [Fin.mk_one]
    rw [h]
    exact stronglyMonotone_lin one_pos two_pos

theorem measurable_bwV (k : Fin 2) : Measurable fun a => bwV a k := by
  refine measurable_continuousMap_of_eval fun x => ?_
  fin_cases k
  · simp only [Fin.zero_eta, bwV, bwV0, Matrix.cons_val_zero, ContinuousMap.coe_mk]
    exact ((measurable_const.add
      (measurable_subtype_coe.comp measurable_jumpType)).mul measurable_const).add measurable_const
  · simp only [Fin.mk_one, bwV, Matrix.cons_val_one]
    exact measurable_const

/-- **Every trader's preference is incomplete**: `(1, 0)` and `(0, 1)` are
incomparable. -/
theorem bewley_incomplete (a : ℝ) :
    ¬ unanimity (fun k => bwV a k) ![1, 0] ![0, 1] ∧
      ¬ unanimity (fun k => bwV a k) ![0, 1] ![1, 0] := by
  have ht := (jumpType a).2.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1
    simp [bwV, bwV1] at this
  · have := h 0
    simp [bwV, bwV0] at this
    linarith

/-- **Witness**: traders `a ∈ [0,1]` with the incomplete unanimity preference of
`(2 + fract (2a)) x₀ + x₁` and `x₀ + 2 x₁`, owning `-log a` of each good: an
equilibrium with incomplete preferences exists at `p ≫ 0`, and it is in the
core. -/
theorem bewley_witness :
    ∃ p x, PositivePrices p ∧
      (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) (fun a => unanimity fun k => bwV a k)
        (fun a => logCharC_nonneg a) integrable_logCharC).IsMaxEquilibrium p x ∧
      (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) (fun a => unanimity fun k => bwV a k)
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x :=
  bewleyEconomy_exists_maxEquilibrium (e := fun a => (logCharC a).2)
    Lyapunov.nonatomic_volume_Icc measurable_bwV stronglyMonotone_bwV measurable_logEndowC
    (fun a => logCharC_nonneg a) integrable_logCharC
    fun i => by rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
