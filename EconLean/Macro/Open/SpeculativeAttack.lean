/-
# Speculative attacks on a fixed exchange rate (Krugman; Flood–Garber)

Krugman (1979), "A Model of Balance-of-Payments Crises", JMCB; Flood and
Garber (1984), "Collapsing Exchange-Rate Regimes: Some Linear Examples",
JIE; Obstfeld and Rogoff, *Foundations*, §8.4.

**Setting.** Logs, continuous time, PPP (`p = s`) and a zero foreign
interest rate, so money demand is `m − s = −α ṡ` with `α > 0`. The money
stock is domestic credit plus reserves, `m = d + r`, and credit grows
linearly, `d(t) = d₀ + μ t` with `μ > 0`. While the peg `s = s̄` holds,
reserves adjust to `r = s̄ − d`. After a collapse reserves are zero and the
rate floats with `m = d`.

**Results.**
* `shadow_ode`, `eq_shadow_add_bubble`, `bubble_free`: with `m = d` the
  money market `d − s = −α ṡ` has the solutions
  `s = s̃ + K e^{t/α}` where `s̃(t) = d(t) + αμ` is the **shadow floating
  rate**; the only solution with `s − d` bounded is `s̃` (we select the
  bubble-free solution). `eq_shadow_add_bubble_after`, `bubble_free_after`
  prove the same on the post-collapse half-line `t > τ`, which is where the
  float actually operates.
* `path_clears`: the path that keeps the peg until `τ` and floats along `s̃`
  afterwards (`sPath`, with reserves `rPath`) clears the money market at
  every `t ≠ τ`.
* `jump_eq`, `continuousAt_iff`: the exchange rate jumps at the collapse by
  `s̃(τ) − s̄ = μ (τ − T)`, so the path is continuous **iff** `τ = T`,
  `T = (s̄ − d₀ − αμ)/μ` (`attackTime`). A later collapse would hand
  speculators an anticipated capital gain, an earlier one a capital loss;
  perfect-foresight no-arbitrage therefore pins the attack at `T`
  (`jump_up_of_late`, `jump_down_of_early`).
* `isEqPath_iff`: a collapse path that clears the market off `τ`, has no
  anticipated jump and never has negative reserves exists iff `τ = T`.
* `attack_before_exhaustion`: the attack comes `α > 0` periods before
  reserves would run out from credit growth alone.
* `reserve_loss`: at the attack reserves fall discretely from `αμ > 0` to
  zero; `money_demand_drop`: this equals the fall in money demand when
  expected depreciation jumps from `0` to `μ`.
* `attackTime_anti`, `attackTime_mono_reserves`: faster credit growth
  brings the attack forward; more initial reserves delay it (within the
  range `αμ < s̄ − d₀` carried by `Params`).

**Deviations.** Perfect foresight; linear credit growth; constant world
prices and interest rate; the bubble-free selection after the collapse.
`Params` assumes `s̄ − d₀ > αμ`, so the attack happens at a positive date
(otherwise it would happen immediately).
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace Econ
namespace SpeculativeAttack

open Real Filter Topology Set

structure Params where
  α : ℝ
  μ : ℝ
  d0 : ℝ
  sbar : ℝ
  hα : 0 < α
  hμ : 0 < μ
  hgap : α * μ < sbar - d0

namespace Params
variable (P : Params)

/-- Domestic credit. -/
def credit (t : ℝ) : ℝ := P.d0 + P.μ * t

/-- The shadow floating exchange rate. -/
def shadow (t : ℝ) : ℝ := P.credit t + P.α * P.μ

theorem hasDerivAt_shadow (t : ℝ) : HasDerivAt P.shadow P.μ t := by
  unfold shadow credit
  simpa using ((hasDerivAt_id t).const_mul P.μ).const_add P.d0 |>.add_const (P.α * P.μ)

/-- The shadow rate solves the floating money market `d − s = −α ṡ`. -/
theorem shadow_ode (t : ℝ) : P.credit t - P.shadow t = -P.α * deriv P.shadow t := by
  rw [(P.hasDerivAt_shadow t).deriv]; unfold shadow; ring

/-- **All floating solutions** are the shadow rate plus a bubble `K e^{t/α}`. -/
theorem eq_shadow_add_bubble {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (h : ∀ t, P.credit t - s t = -P.α * deriv s t) :
    ∃ K, ∀ t, s t = P.shadow t + K * exp (t / P.α) := by
  have hα := P.hα.ne'
  set u : ℝ → ℝ := fun t => (s t - P.shadow t) * exp (-(t / P.α))
  have hu : ∀ t, HasDerivAt u 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => s t - P.shadow t) (deriv s t - P.μ) t :=
      (hs t).hasDerivAt.sub (P.hasDerivAt_shadow t)
    have h2 : HasDerivAt (fun t => exp (-(t / P.α))) (exp (-(t / P.α)) * (-(1 / P.α))) t := by
      have : HasDerivAt (fun t : ℝ => -(t / P.α)) (-(1 / P.α)) t := by
        have := (((hasDerivAt_id t).div_const P.α).neg)
        simpa [Pi.neg_def] using this
      exact this.exp
    convert h1.mul h2 using 1
    have ht := h t
    unfold shadow at *
    field_simp
    linear_combination (-(exp (-(t / P.α)))) * ht
  have hconst : ∀ t, u t = u 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) t 0
  refine ⟨u 0, fun t => ?_⟩
  have := hconst t
  simp only [u] at this
  have he : exp (-(t / P.α)) * exp (t / P.α) = 1 := by rw [← exp_add]; simp
  calc s t = P.shadow t + (s t - P.shadow t) * exp (-(t / P.α)) * exp (t / P.α) := by
        rw [mul_assoc, he, mul_one]; ring
    _ = P.shadow t + u 0 * exp (t / P.α) := by rw [this]

/-- **Bubble-free selection**: the only floating solution with `s − d`
bounded is the shadow rate. -/
theorem bubble_free {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (h : ∀ t, P.credit t - s t = -P.α * deriv s t) {B : ℝ} (hB : ∀ t, |s t - P.credit t| ≤ B) :
    s = P.shadow := by
  obtain ⟨K, hK⟩ := P.eq_shadow_add_bubble hs h
  by_cases hK0 : K = 0
  · funext t; rw [hK t, hK0]; simp
  · exfalso
    have hgrow : Tendsto (fun t : ℝ => |K| * exp (t / P.α)) atTop atTop := by
      have : Tendsto (fun t : ℝ => t / P.α) atTop atTop := tendsto_id.atTop_div_const P.hα
      exact (tendsto_exp_atTop.comp this).const_mul_atTop (abs_pos.2 hK0)
    obtain ⟨t, ht⟩ := (hgrow.eventually_gt_atTop (B + P.α * P.μ)).exists
    have := hB t
    rw [hK t] at this
    unfold shadow at this
    have e : P.credit t + P.α * P.μ + K * exp (t / P.α) - P.credit t =
        P.α * P.μ + K * exp (t / P.α) := by ring
    rw [e] at this
    have h1 : |K * exp (t / P.α)| = |K| * exp (t / P.α) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
    have h2 := abs_sub_abs_le_abs_sub (K * exp (t / P.α)) (-(P.α * P.μ))
    rw [sub_neg_eq_add, add_comm, abs_neg, h1, abs_of_pos (mul_pos P.hα P.hμ)] at h2
    linarith

/-- **All post-collapse floating solutions** (on the half-line `t > τ`) are
the shadow rate plus a bubble `K e^{t/α}`. -/
theorem eq_shadow_add_bubble_after (τ : ℝ) {s : ℝ → ℝ}
    (hs : ∀ t, τ < t → DifferentiableAt ℝ s t)
    (h : ∀ t, τ < t → P.credit t - s t = -P.α * deriv s t) :
    ∃ K, ∀ t, τ < t → s t = P.shadow t + K * exp (t / P.α) := by
  have hα := P.hα.ne'
  set u : ℝ → ℝ := fun t => (s t - P.shadow t) * exp (-(t / P.α))
  have hu : ∀ t, τ < t → HasDerivAt u 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => s t - P.shadow t) (deriv s t - P.μ) t :=
      (hs t ht).hasDerivAt.sub (P.hasDerivAt_shadow t)
    have h2 : HasDerivAt (fun t => exp (-(t / P.α))) (exp (-(t / P.α)) * (-(1 / P.α))) t := by
      have : HasDerivAt (fun t : ℝ => -(t / P.α)) (-(1 / P.α)) t := by
        have := (((hasDerivAt_id t).div_const P.α).neg)
        simpa [Pi.neg_def] using this
      exact this.exp
    convert h1.mul h2 using 1
    have ht' := h t ht
    unfold shadow at *
    field_simp
    linear_combination (-(exp (-(t / P.α)))) * ht'
  have t0 : τ + 1 ∈ Ioi τ := by simp
  refine ⟨u (τ + 1), fun t ht => ?_⟩
  have hc : u t = u (τ + 1) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hu x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hu x hx).deriv) ht t0
  simp only [u] at hc
  have he : exp (-(t / P.α)) * exp (t / P.α) = 1 := by rw [← exp_add]; simp
  calc s t = P.shadow t + (s t - P.shadow t) * exp (-(t / P.α)) * exp (t / P.α) := by
        rw [mul_assoc, he, mul_one]; ring
    _ = P.shadow t + u (τ + 1) * exp (t / P.α) := by rw [hc]

/-- **Bubble-free selection after the collapse**: on the post-collapse
half-line `t > τ`, the only floating solution with `s − d` bounded there is
the shadow rate. -/
theorem bubble_free_after (τ : ℝ) {s : ℝ → ℝ}
    (hs : ∀ t, τ < t → DifferentiableAt ℝ s t)
    (h : ∀ t, τ < t → P.credit t - s t = -P.α * deriv s t) {B : ℝ}
    (hB : ∀ t, τ < t → |s t - P.credit t| ≤ B) :
    ∀ t, τ < t → s t = P.shadow t := by
  obtain ⟨K, hK⟩ := P.eq_shadow_add_bubble_after τ hs h
  by_cases hK0 : K = 0
  · intro t ht; rw [hK t ht, hK0]; simp
  · exfalso
    have hgrow : Tendsto (fun t : ℝ => |K| * exp (t / P.α)) atTop atTop := by
      have : Tendsto (fun t : ℝ => t / P.α) atTop atTop := tendsto_id.atTop_div_const P.hα
      exact (tendsto_exp_atTop.comp this).const_mul_atTop (abs_pos.2 hK0)
    obtain ⟨t, ht, ht'⟩ :=
      ((hgrow.eventually_gt_atTop (B + P.α * P.μ)).and (eventually_gt_atTop τ)).exists
    have := hB t ht'
    rw [hK t ht'] at this
    unfold shadow at this
    have e : P.credit t + P.α * P.μ + K * exp (t / P.α) - P.credit t =
        P.α * P.μ + K * exp (t / P.α) := by ring
    rw [e] at this
    have h1 : |K * exp (t / P.α)| = |K| * exp (t / P.α) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
    have h2 := abs_sub_abs_le_abs_sub (K * exp (t / P.α)) (-(P.α * P.μ))
    rw [sub_neg_eq_add, add_comm, abs_neg, h1, abs_of_pos (mul_pos P.hα P.hμ)] at h2
    linarith

/-- The attack time. -/
def attackTime : ℝ := (P.sbar - P.d0 - P.α * P.μ) / P.μ

/-- The time at which reserves would be exhausted absent an attack. -/
def exhaustion : ℝ := (P.sbar - P.d0) / P.μ

theorem attackTime_pos : 0 < P.attackTime := by
  unfold attackTime; exact div_pos (by linarith [P.hgap]) P.hμ

/-- The exchange-rate path when the peg collapses at `τ`. -/
def sPath (τ t : ℝ) : ℝ := if t < τ then P.sbar else P.shadow t

/-- The reserve path when the peg collapses at `τ`. -/
def rPath (τ t : ℝ) : ℝ := if t < τ then P.sbar - P.credit t else 0

/-- **The path clears the money market** `d + r − s = −α ṡ` away from `τ`. -/
theorem path_clears (τ : ℝ) {t : ℝ} (ht : t ≠ τ) :
    ∃ s', HasDerivAt (P.sPath τ) s' t ∧ P.credit t + P.rPath τ t - P.sPath τ t = -P.α * s' := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨0, ?_, ?_⟩
    · apply (hasDerivAt_const t P.sbar).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [sPath, show x < τ from hx]
    · simp [sPath, rPath, h]
  · refine ⟨P.μ, ?_, ?_⟩
    · apply (P.hasDerivAt_shadow t).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp [sPath, not_lt.2 (le_of_lt (show τ < x from hx))]
    · simp only [sPath, rPath, not_lt.2 h.le, ite_false]; unfold shadow; ring

/-- **The jump at the collapse**: `s̃(τ) − s̄ = μ (τ − T)`. -/
theorem jump_eq (τ : ℝ) : P.sPath τ τ - P.sbar = P.μ * (τ - P.attackTime) := by
  simp only [sPath, lt_irrefl, ite_false]
  unfold shadow credit attackTime
  have := P.hμ.ne'
  field_simp; ring

/-- A collapse later than `T` makes the rate jump **up** (an anticipated
capital gain for speculators holding foreign currency). -/
theorem jump_up_of_late {τ : ℝ} (h : P.attackTime < τ) : P.sbar < P.sPath τ τ := by
  have := P.jump_eq τ; nlinarith [P.hμ]

/-- A collapse earlier than `T` makes the rate jump **down** (a capital
loss for speculators who bought reserves). -/
theorem jump_down_of_early {τ : ℝ} (h : τ < P.attackTime) : P.sPath τ τ < P.sbar := by
  have := P.jump_eq τ; nlinarith [P.hμ]

/-- **No-arbitrage pins the attack date**: the path is continuous at the
collapse iff the collapse happens at `T`. -/
theorem continuousAt_iff (τ : ℝ) : ContinuousAt (P.sPath τ) τ ↔ τ = P.attackTime := by
  constructor
  · intro h
    have hl : Tendsto (P.sPath τ) (𝓝[<] τ) (𝓝 (P.sPath τ τ)) := h.tendsto.mono_left nhdsWithin_le_nhds
    have hc : Tendsto (P.sPath τ) (𝓝[<] τ) (𝓝 P.sbar) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [sPath, show x < τ from hx]
    have heq := tendsto_nhds_unique hl hc
    have := P.jump_eq τ
    rw [heq, sub_self] at this
    have := (mul_eq_zero.1 this.symm).resolve_left P.hμ.ne'
    linarith
  · rintro rfl
    have hval : P.sPath P.attackTime P.attackTime = P.sbar := by
      have := P.jump_eq P.attackTime; rw [sub_self, mul_zero] at this; linarith
    have hcs : ContinuousAt P.shadow P.attackTime := (P.hasDerivAt_shadow _).continuousAt
    rw [ContinuousAt, hval]
    have hs : P.shadow P.attackTime = P.sbar := by
      have := hval; simp only [sPath, lt_irrefl, ite_false] at this; exact this
    have h1 : Tendsto (P.sPath P.attackTime) (𝓝[<] P.attackTime) (𝓝 P.sbar) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [sPath, show x < P.attackTime from hx]
    have h2 : Tendsto (P.sPath P.attackTime) (𝓝[≥] P.attackTime) (𝓝 P.sbar) := by
      rw [← hs]
      apply (hcs.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [sPath, not_lt.2 (show P.attackTime ≤ x from hx)]
    have := h1.sup h2
    rwa [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ] at this

/-- **The attack happens `α > 0` periods before natural exhaustion.** -/
theorem attack_before_exhaustion :
    P.exhaustion - P.attackTime = P.α ∧ P.attackTime < P.exhaustion := by
  have h : P.exhaustion - P.attackTime = P.α := by
    unfold exhaustion attackTime; have := P.hμ.ne'; field_simp; ring
  exact ⟨h, by linarith [P.hα]⟩

/-- A **perfect-foresight collapse equilibrium** with collapse date `τ`: the
money market clears away from `τ`, the exchange rate has no anticipated
jump at `τ`, and reserves are never negative. -/
def IsEqPath (τ : ℝ) : Prop :=
  (∀ t, t ≠ τ → ∃ s', HasDerivAt (P.sPath τ) s' t ∧
      P.credit t + P.rPath τ t - P.sPath τ t = -P.α * s') ∧
    ContinuousAt (P.sPath τ) τ ∧ ∀ t, 0 ≤ P.rPath τ t

/-- **The unique equilibrium collapse date is `T`.** -/
theorem isEqPath_iff (τ : ℝ) : P.IsEqPath τ ↔ τ = P.attackTime := by
  constructor
  · rintro ⟨-, hc, -⟩; exact (P.continuousAt_iff τ).1 hc
  · rintro rfl
    refine ⟨fun t ht => P.path_clears _ ht, (P.continuousAt_iff _).2 rfl, fun t => ?_⟩
    unfold rPath
    split_ifs with h
    · have hv : P.sbar - P.credit P.attackTime = P.α * P.μ := by
        unfold credit attackTime; have := P.hμ.ne'; field_simp; ring
      have : P.credit t ≤ P.credit P.attackTime := by
        unfold credit; nlinarith [P.hμ]
      nlinarith [mul_pos P.hα P.hμ]
    · exact le_refl 0

/-- **The reserve loss at the attack**: reserves fall from `αμ > 0` (the
limit from the left) to zero. -/
theorem reserve_loss :
    Tendsto (P.rPath P.attackTime) (𝓝[<] P.attackTime) (𝓝 (P.α * P.μ)) ∧
      P.rPath P.attackTime P.attackTime = 0 ∧ 0 < P.α * P.μ := by
  refine ⟨?_, by simp [rPath], mul_pos P.hα P.hμ⟩
  have hv : P.sbar - P.credit P.attackTime = P.α * P.μ := by
    unfold credit attackTime; have := P.hμ.ne'; field_simp; ring
  have hc : Continuous fun t => P.sbar - P.credit t := by unfold credit; fun_prop
  rw [← hv]
  apply ((hc.tendsto P.attackTime).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [rPath, show x < P.attackTime from hx]

/-- **Money supply and money demand fall by the same amount**: before the
attack money is `s̄` (demand at zero expected depreciation); right after it
is `d(T) = s̄ − α μ`, money demand at the floating rate `s̄` with expected
depreciation `μ`. -/
theorem money_demand_drop :
    P.credit P.attackTime = P.sbar - P.α * deriv P.shadow P.attackTime := by
  rw [(P.hasDerivAt_shadow _).deriv]
  unfold credit attackTime; have := P.hμ.ne'; field_simp; ring

/-- **Faster credit growth brings the attack forward.** -/
theorem attackTime_anti (Q : Params) (hα : P.α = Q.α) (hd : P.d0 = Q.d0) (hs : P.sbar = Q.sbar)
    (hμμ : P.μ < Q.μ) : Q.attackTime < P.attackTime := by
  have e1 : Q.attackTime = (Q.sbar - Q.d0) / Q.μ - Q.α := by
    unfold attackTime; have := Q.hμ.ne'; field_simp
  have e2 : P.attackTime = (P.sbar - P.d0) / P.μ - P.α := by
    unfold attackTime; have := P.hμ.ne'; field_simp
  rw [e1, e2, hα, hd, hs]
  have hgap : 0 < Q.sbar - Q.d0 := by linarith [Q.hgap, mul_pos Q.hα Q.hμ]
  have : (Q.sbar - Q.d0) / Q.μ < (Q.sbar - Q.d0) / P.μ :=
    div_lt_div_of_pos_left hgap P.hμ (hμμ)
  linarith

/-- **More initial reserves delay the attack.** -/
theorem attackTime_mono_reserves (Q : Params) (hα : P.α = Q.α) (hμ : P.μ = Q.μ)
    (hgap : P.sbar - P.d0 < Q.sbar - Q.d0) : P.attackTime < Q.attackTime := by
  unfold attackTime; rw [hα, hμ]
  exact div_lt_div_of_pos_right (by linarith) Q.hμ

end Params
end SpeculativeAttack
end Econ

end
