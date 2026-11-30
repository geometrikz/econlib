/-
# A representative agent under complete markets (Constantinides 1982)

Constantinides, "Intertemporal Asset Pricing with Heterogeneous Consumers and
without Demand Aggregation", Journal of Business 55 (1982); see also
Ljungqvist–Sargent ch. 8 and Duffie, *Dynamic Asset Pricing Theory* §1.E.

**The economy.** Finitely many consumers `i ∈ I` and finitely many date-events
`s ∈ S` (a finite event tree flattened). Consumer `i` ranks positive consumption
plans `c : S → ℝ` by `V_i(c) = Σ_s w(s) u_i(c(s))`, where `w(s) > 0` collects
discounting and probabilities (common to all consumers), and `u_i` is concave,
differentiable and strictly increasing on `(0, ∞)`. Consumers own endowments
`e_i(s) > 0` and trade a complete set of Arrow–Debreu claims at date-0 prices
`q(s) > 0`.

**Results.**
* `foc`: at a competitive equilibrium, every consumer equalises marginal utility
  per unit of price across date-events: `w(s) u_i'(c_i(s)) / q(s)` does not
  depend on `s`.
* `optimal_of_foc`: conversely, a budget-exhausting plan satisfying these
  first-order conditions is optimal (concavity).
* With Negishi weights `λ_i = 1 / (marginal utility of wealth of i)`, define the
  representative utility `U(C) = sup { Σ_i λ_i u_i(c_i) : c_i > 0, Σ_i c_i = C }`.
  - `U_aggregate`: the equilibrium allocation attains `U` at aggregate
    consumption `C(s) = Σ_i e_i(s)` (it is a planner's allocation);
  - `U_supergradient`: `q(s) / w(s)` is a supergradient of `U` at `C(s)`;
  - `U_hasDerivAt`: `U` is differentiable at `C(s)` with `U'(C(s)) = q(s)/w(s)`,
    i.e. `q(s) = w(s) U'(C(s))`, the representative agent's pricing equation
    (`representative_pricing` restates it for any derivative of `U` there);
  - `representative_optimal`: at the equilibrium prices, consuming the
    aggregate endowment is optimal for the representative agent
    `Σ_s w(s) U(C(s))` among all plans of no greater value.

So complete-markets equilibrium prices are those of a single agent with
utility `U` who consumes the aggregate endowment, whatever the heterogeneity in
preferences and endowments, as long as beliefs and discounting are common.

**Scope.** Finite date-events; common `w`; interior equilibria (consumption
is required to be positive, as with Inada utilities); the theorem is
conditional on an equilibrium existing (no existence result here). The representative utility
depends on the equilibrium through the weights `λ`, as in Constantinides.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace Econ

namespace Constantinides

open Filter Topology Set Finset

/-- Tangent-line inequality for a concave function on `(0, ∞)`. -/
theorem concave_tangent {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) {x y d : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hd : HasDerivAt f d x) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have := hf.slope_le_of_hasDerivAt (mem_Ioi.2 hx) (mem_Ioi.2 hy) h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hf.le_slope_of_hasDerivAt (mem_Ioi.2 hy) (mem_Ioi.2 hx) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- A complete-markets exchange economy with time-separable expected utility. -/
structure Economy (I S : Type*) [Fintype I] [Fintype S] where
  /-- Common weights on date-events (discounting × probability). -/
  w : S → ℝ
  /-- Period utility of each consumer. -/
  u : I → ℝ → ℝ
  /-- Marginal utility of each consumer. -/
  u' : I → ℝ → ℝ
  /-- Endowments. -/
  e : I → S → ℝ
  w_pos : ∀ s, 0 < w s
  u_concave : ∀ i, ConcaveOn ℝ (Ioi 0) (u i)
  u_deriv : ∀ i x, 0 < x → HasDerivAt (u i) (u' i x) x
  u'_pos : ∀ i x, 0 < x → 0 < u' i x
  e_pos : ∀ i s, 0 < e i s

variable {I S : Type*} [Fintype I] [Fintype S] (E : Economy I S)

namespace Economy

/-- Lifetime expected utility of consumer `i`. -/
noncomputable def V (i : I) (c : S → ℝ) : ℝ := ∑ s, E.w s * E.u i (c s)

/-- The budget set of consumer `i` at prices `q`. -/
def Budget (q : S → ℝ) (i : I) (c : S → ℝ) : Prop :=
  (∀ s, 0 < c s) ∧ ∑ s, q s * c s ≤ ∑ s, q s * E.e i s

/-- Aggregate endowment. -/
def C (s : S) : ℝ := ∑ i, E.e i s

/-- A complete-markets (Arrow–Debreu) competitive equilibrium. Budget sets
contain only positive plans, so this is an interior equilibrium. -/
structure IsEquilibrium (q : S → ℝ) (c : I → S → ℝ) : Prop where
  q_pos : ∀ s, 0 < q s
  budget : ∀ i, E.Budget q i (c i)
  optimal : ∀ i c', E.Budget q i c' → E.V i c' ≤ E.V i (c i)
  clear : ∀ s, ∑ i, c i s = E.C s

/-- **Sufficiency of first-order conditions.** -/
theorem optimal_of_foc {q : S → ℝ} {i : I} {c : S → ℝ} (hc : ∀ s, 0 < c s) {μ : ℝ} (hμ : 0 < μ)
    (hfoc : ∀ s, E.w s * E.u' i (c s) = μ * q s) (hb : ∑ s, q s * c s = ∑ s, q s * E.e i s)
    (c' : S → ℝ) (hc' : E.Budget q i c') : E.V i c' ≤ E.V i c := by
  have h1 : E.V i c' ≤ ∑ s, E.w s * (E.u i (c s) + E.u' i (c s) * (c' s - c s)) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (concave_tangent (E.u_concave i) (hc s) (hc'.1 s) (E.u_deriv i _ (hc s))) (E.w_pos s).le
  have h2 : ∑ s, E.w s * (E.u i (c s) + E.u' i (c s) * (c' s - c s)) =
      E.V i c + μ * (∑ s, q s * c' s - ∑ s, q s * c s) := by
    unfold V
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by
      have := hfoc s
      linear_combination (c' s - c s) * this
  have := hc'.2
  nlinarith

/-- Marginal utility of wealth of consumer `i`, measured in date-event `s`. -/
noncomputable def mu (q : S → ℝ) (c : I → S → ℝ) (i : I) (s : S) : ℝ :=
  E.w s * E.u' i (c i s) / q s

/-- **First-order conditions.** At an equilibrium, `w(s) u_i'(c_i(s)) / q(s)` is
the same in every date-event. -/
theorem foc {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (i : I) (s s' : S) :
    E.mu q c i s = E.mu q c i s' := by
  classical
  have hc := (h.budget i).1
  -- direction: buy `1/q s` of `s`, sell `1/q s'` of `s'`
  set a : S → ℝ := fun t => (if t = s then 1 / q s else 0) - (if t = s' then 1 / q s' else 0)
  set g : ℝ → ℝ := fun ε => ∑ t, E.w t * E.u i (c i t + ε * a t)
  have hder : HasDerivAt g (∑ t, E.w t * (E.u' i (c i t) * a t)) 0 := by
    refine HasDerivAt.fun_sum (u := univ) (A := fun t ε => E.w t * E.u i (c i t + ε * a t))
      fun t _ => ?_
    have h1 : HasDerivAt (fun ε : ℝ => c i t + ε * a t) (a t) 0 := by
      simpa using (hasDerivAt_mul_const (x := (0 : ℝ)) (a t)).const_add (c i t)
    have h2 : HasDerivAt (E.u i) (E.u' i (c i t)) (c i t + 0 * a t) := by
      simpa using E.u_deriv i _ (hc t)
    exact (h2.comp 0 h1).const_mul (E.w t)
  have hpos : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t, 0 < c i t + ε * a t := by
    rw [eventually_all]
    intro t
    have hcont : Continuous fun ε : ℝ => c i t + ε * a t := by fun_prop
    have : Tendsto (fun ε : ℝ => c i t + ε * a t) (𝓝 0) (𝓝 (c i t)) :=
      hcont.tendsto' 0 _ (by simp)
    exact this.eventually (lt_mem_nhds (hc t))
  have hqa : ∑ t, q t * a t = 0 := by
    simp only [a, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [mul_one_div_cancel (h.q_pos s).ne', mul_one_div_cancel (h.q_pos s').ne', sub_self]
  have hmax : IsLocalMax g 0 := by
    filter_upwards [hpos] with ε hε
    have hb : E.Budget q i fun t => c i t + ε * a t := by
      refine ⟨hε, ?_⟩
      have : ∑ t, q t * (c i t + ε * a t) = ∑ t, q t * c i t + ε * ∑ t, q t * a t := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
      rw [this, hqa, mul_zero, add_zero]
      exact (h.budget i).2
    have := h.optimal i _ hb
    simpa [g, V] using this
  have hz := hmax.hasDerivAt_eq_zero hder
  have : ∑ t, E.w t * (E.u' i (c i t) * a t) = E.mu q c i s - E.mu q c i s' := by
    simp only [a, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ,
      ite_true, mu]
    ring
  linarith

theorem mu_pos {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (i : I) (s : S) :
    0 < E.mu q c i s :=
  div_pos (mul_pos (E.w_pos s) (E.u'_pos i _ ((h.budget i).1 s))) (h.q_pos s)

/-- Negishi weights: the reciprocal marginal utility of wealth, read off at a
reference date-event `s₀` (by `foc` any other date-event gives the same). -/
noncomputable def lam (q : S → ℝ) (c : I → S → ℝ) (s₀ : S) (i : I) : ℝ := 1 / E.mu q c i s₀

/-- With these weights, weighted marginal utilities equal state prices per unit
weight: `λ_i w(s) u_i'(c_i(s)) = q(s)` for every consumer. -/
theorem lam_mul {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ : S) (i : I) (s : S) :
    E.lam q c s₀ i * E.u' i (c i s) = q s / E.w s := by
  have hm := E.foc h i s₀ s
  have hq := h.q_pos s
  have hw := E.w_pos s
  have hu := E.u'_pos i _ ((h.budget i).1 s)
  unfold lam
  rw [hm]
  unfold mu
  field_simp

/-- The representative agent's period utility with weights `λ`:
`U(C) = sup { Σ_i λ_i u_i(c_i) : c_i > 0, Σ_i c_i = C }`. -/
noncomputable def U (lam : I → ℝ) (C : ℝ) : ℝ :=
  sSup {v | ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = C ∧ v = ∑ i, lam i * E.u i (c i)}

/-- Planner's bound: every split of `C'` is worth at most the equilibrium split
of `C(s)` plus `(q(s)/w(s)) (C' - C(s))`. -/
theorem planner_bound {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ s : S)
    (c' : I → ℝ) (hc' : ∀ i, 0 < c' i) :
    ∑ i, E.lam q c s₀ i * E.u i (c' i) ≤
      ∑ i, E.lam q c s₀ i * E.u i (c i s) + q s / E.w s * (∑ i, c' i - E.C s) := by
  have hl : ∀ i, 0 ≤ E.lam q c s₀ i := fun i => (one_div_pos.2 (E.mu_pos h i s₀)).le
  calc ∑ i, E.lam q c s₀ i * E.u i (c' i)
      ≤ ∑ i, E.lam q c s₀ i * (E.u i (c i s) + E.u' i (c i s) * (c' i - c i s)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (concave_tangent (E.u_concave i)
          ((h.budget i).1 s) (hc' i) (E.u_deriv i _ ((h.budget i).1 s))) (hl i)
    _ = ∑ i, E.lam q c s₀ i * E.u i (c i s) + q s / E.w s * (∑ i, c' i - E.C s) := by
        rw [← h.clear s, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          have := E.lam_mul h s₀ i s
          linear_combination (c' i - c i s) * this

theorem U_set_nonempty [Nonempty I] (lam : I → ℝ) {C' : ℝ} (hC : 0 < C') :
    {v | ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = C' ∧ v = ∑ i, lam i * E.u i (c i)}.Nonempty := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨_, fun _ => C' / Fintype.card I, fun _ => div_pos hC hn, ?_, rfl⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **The equilibrium allocation is a planner's allocation**: it attains the
representative utility at aggregate consumption. -/
theorem U_aggregate {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ s : S) :
    E.U (E.lam q c s₀) (E.C s) = ∑ i, E.lam q c s₀ i * E.u i (c i s) := by
  refine IsGreatest.csSup_eq ⟨⟨fun i => c i s, fun i => (h.budget i).1 s, h.clear s, rfl⟩, ?_⟩
  rintro v ⟨c', hc', hsum, rfl⟩
  have := E.planner_bound h s₀ s c' hc'
  rw [hsum, sub_self, mul_zero, add_zero] at this
  exact this

/-- **Supergradient**: `q(s)/w(s)` is a supergradient of `U` at `C(s)`. -/
theorem U_supergradient [Nonempty I] {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c)
    (s₀ s : S) {C' : ℝ} (hC : 0 < C') :
    E.U (E.lam q c s₀) C' ≤ E.U (E.lam q c s₀) (E.C s) + q s / E.w s * (C' - E.C s) := by
  rw [E.U_aggregate h s₀ s]
  refine csSup_le (E.U_set_nonempty _ hC) ?_
  rintro v ⟨c', hc', hsum, rfl⟩
  have := E.planner_bound h s₀ s c' hc'
  rwa [hsum] at this

theorem C_pos [Nonempty I] (s : S) : 0 < E.C s :=
  sum_pos (fun i _ => E.e_pos i s) univ_nonempty

/-- **Representative-agent pricing**, stated for any derivative of `U` at
aggregate consumption (one exists by `U_hasDerivAt`): `q(s) = w(s) U'(C(s))`. -/
theorem representative_pricing [Nonempty I] {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c)
    (s₀ s : S) {d : ℝ} (hd : HasDerivAt (E.U (E.lam q c s₀)) d (E.C s)) : q s = E.w s * d := by
  set m := q s / E.w s
  have hmax : IsLocalMax (fun y => E.U (E.lam q c s₀) y - m * y) (E.C s) := by
    filter_upwards [lt_mem_nhds (E.C_pos s)] with y hy
    have := E.U_supergradient h s₀ s hy
    show _ ≤ _
    linarith
  have := hmax.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id _).const_mul m))
  have hw := (E.w_pos s).ne'
  simp only [mul_one] at this
  have : d = m := by linarith
  rw [this]; simp only [m]; field_simp

/-- The Negishi weights do not depend on the reference date-event. -/
theorem lam_indep {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ s₁ : S) :
    E.lam q c s₀ = E.lam q c s₁ := funext fun i => by unfold lam; rw [E.foc h i s₀ s₁]

/-- **Envelope theorem for the representative agent.** `U` is differentiable at
aggregate consumption with `U'(C(s)) = q(s) / w(s)`. -/
theorem U_hasDerivAt [Nonempty I] {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c)
    (s₀ s : S) : HasDerivAt (E.U (E.lam q c s₀)) (q s / E.w s) (E.C s) := by
  classical
  obtain ⟨i₁⟩ := ‹Nonempty I›
  set L := E.lam q c s₀
  set m := q s / E.w s
  -- the split that gives all of the change in `C` to consumer `i₁`
  set F : ℝ → ℝ := fun y => ∑ i, L i * E.u i (c i s + if i = i₁ then y - E.C s else 0)
  have hF : HasDerivAt F m (E.C s) := by
    have hd : HasDerivAt F (∑ i, L i * (E.u' i (c i s) * if i = i₁ then 1 else 0)) (E.C s) := by
      refine HasDerivAt.fun_sum (u := univ)
        (A := fun i y => L i * E.u i (c i s + if i = i₁ then y - E.C s else 0)) fun i _ => ?_
      by_cases hi : i = i₁
      · subst hi
        simp only [ite_true, mul_one]
        have h1 : HasDerivAt (fun y => c i s + (y - E.C s)) 1 (E.C s) :=
          ((hasDerivAt_id _).sub_const _).const_add _
        have h2 : HasDerivAt (E.u i) (E.u' i (c i s)) (c i s + (E.C s - E.C s)) := by
          simpa using E.u_deriv i _ ((h.budget i).1 s)
        simpa using (HasDerivAt.comp (h₂ := E.u i) (h := fun y => c i s + (y - E.C s)) (E.C s)
          h2 h1).const_mul (L i)
      · simp only [hi, ite_false, add_zero, mul_zero]
        exact hasDerivAt_const _ _
    convert hd using 1
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    exact (E.lam_mul h s₀ i₁ s).symm
  have hF0 : F (E.C s) = E.U L (E.C s) := by
    simp only [F, sub_self, ite_self, add_zero]
    exact (E.U_aggregate h s₀ s).symm
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hF
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hpos1 : ∀ᶠ y in 𝓝 (E.C s), 0 < c i₁ s + (y - E.C s) := by
    have hcont : Continuous fun y : ℝ => c i₁ s + (y - E.C s) := by fun_prop
    exact (hcont.tendsto' (E.C s) _ (by simp)).eventually (lt_mem_nhds ((h.budget i₁).1 s))
  filter_upwards [hpos1, lt_mem_nhds (E.C_pos s)] with y h1 h2
  have hup := E.U_supergradient h s₀ s h2
  have hlo : F y ≤ E.U L y := by
    refine le_csSup ⟨E.U L (E.C s) + m * (y - E.C s), ?_⟩ ⟨fun i => c i s + if i = i₁ then
      y - E.C s else 0, fun i => ?_, ?_, rfl⟩
    · rintro v ⟨c', hc', hsum, rfl⟩
      have := E.planner_bound h s₀ s c' hc'
      rw [hsum, ← E.U_aggregate h s₀ s] at this
      exact this
    · by_cases hi : i = i₁
      · subst hi; simpa using h1
      · simpa [hi] using (h.budget i).1 s
    · rw [sum_add_distrib, h.clear s, sum_ite_eq']; simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hF0]
  simp only [smul_eq_mul]
  have hup' : E.U L y - E.U L (E.C s) - (y - E.C s) * m ≤ 0 := by
    have : m * (y - E.C s) = (y - E.C s) * m := mul_comm _ _
    linarith
  rw [abs_of_nonpos hup', abs_of_nonpos (by linarith)]
  linarith

/-- **Representative-agent optimality.** At the equilibrium prices, among all
positive aggregate plans `C'` costing no more than the aggregate endowment, the
aggregate endowment maximises `Σ_s w(s) U(C'(s))`. -/
theorem representative_optimal [Nonempty I] {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c)
    (s₀ : S) (C' : S → ℝ) (hC' : ∀ s, 0 < C' s) (hb : ∑ s, q s * C' s ≤ ∑ s, q s * E.C s) :
    ∑ s, E.w s * E.U (E.lam q c s₀) (C' s) ≤ ∑ s, E.w s * E.U (E.lam q c s₀) (E.C s) := by
  have h1 : ∑ s, E.w s * E.U (E.lam q c s₀) (C' s) ≤
      ∑ s, E.w s * (E.U (E.lam q c s₀) (E.C s) + q s / E.w s * (C' s - E.C s)) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (E.U_supergradient h s₀ s (hC' s))
      (E.w_pos s).le
  have h2 : ∑ s, E.w s * (E.U (E.lam q c s₀) (E.C s) + q s / E.w s * (C' s - E.C s)) =
      ∑ s, E.w s * E.U (E.lam q c s₀) (E.C s) + (∑ s, q s * C' s - ∑ s, q s * E.C s) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by
      have := (E.w_pos s).ne'
      field_simp
  linarith

end Economy

/-- A non-vacuity witness: two log-utility consumers, two equally likely
date-events, endowments `(1, 3)` and `(2, 1)`. -/
noncomputable def example₁ : Economy (Fin 2) (Fin 2) where
  w := fun _ => 1 / 2
  u := fun _ => Real.log
  u' := fun _ x => x⁻¹
  e := ![![1, 3], ![2, 1]]
  w_pos := fun _ => by norm_num
  u_concave := fun _ => strictConcaveOn_log_Ioi.concaveOn
  u_deriv := fun _ x hx => Real.hasDerivAt_log hx.ne'
  u'_pos := fun _ x hx => inv_pos.2 hx
  e_pos := fun i s => by fin_cases i <;> fin_cases s <;> norm_num

/-- The equilibrium of `example₁`: prices `q = (1/6, 1/8)`; consumer shares of
the aggregate endowment `(3, 4)` are `13/24` and `11/24`. -/
theorem example₁_equilibrium :
    example₁.IsEquilibrium ![1 / 6, 1 / 8] ![![13 / 8, 13 / 6], ![11 / 8, 11 / 6]] := by
  have hb : ∀ i, example₁.Budget ![1 / 6, 1 / 8] i (![![13 / 8, 13 / 6], ![11 / 8, 11 / 6]] i) := by
    intro i
    refine ⟨fun s => by fin_cases i <;> fin_cases s <;> norm_num, ?_⟩
    fin_cases i <;> simp [example₁, Fin.sum_univ_two] <;> norm_num
  refine ⟨fun s => by fin_cases s <;> norm_num, hb, fun i c' hc' => ?_, fun s => ?_⟩
  · refine example₁.optimal_of_foc (hb i).1 (μ := if i = 0 then 24 / 13 else 24 / 11)
      (by split_ifs <;> norm_num) (fun s => ?_) ?_ c' hc'
    · fin_cases i <;> fin_cases s <;> simp [example₁] <;> norm_num
    · fin_cases i <;> simp [example₁, Fin.sum_univ_two] <;> norm_num
  · fin_cases s <;> simp [Economy.C, example₁, Fin.sum_univ_two] <;> norm_num

end Constantinides

end Econ
