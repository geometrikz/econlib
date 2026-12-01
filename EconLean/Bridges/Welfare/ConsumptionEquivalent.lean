/-
# Consumption-equivalent welfare across micro, macro and behavioral economics (bridge B10)

Macroeconomists measure welfare by the **consumption equivalent** (CE): the
uniform proportional change `λ` in an agent's status-quo consumption that
gives the agent the same utility as the alternative (Lucas 1987; the "total cost" of Alvarez and
Jermann 2004; their marginal cost is not formalized). Microeconomists rank allocations by Pareto; behavioral welfare
economics (Bernheim and Rangel 2009) ranks by unambiguous choice. This file
proves when the three agree.

**Setting.** For one agent, `w λ` is the utility of the status quo with
consumption scaled by `1 + λ` (`λ > -1`), and `v` the utility of the
alternative. `IsCE w v λ` means `-1 < λ ∧ w λ = v`.

**Results.**
* `isCE_unique`, `exists_isCE`: with `w` strictly increasing on `λ > -1`,
  the CE is unique; with `w` continuous it exists when `v` lies between two
  scaled utilities (intermediate value theorem).
* `isCE_nonneg_iff`, `isCE_pos_iff`: the CE is nonnegative (positive) iff the
  alternative is weakly (strictly) better.
* `isCE_comp_iff`: the CE is invariant under any transformation of utility
  that is injective on the relevant utility values, and so ordinal: unchanged
  by strictly increasing ones there, such as `log` of positive utilities.
* `pareto_iff_ce` (micro ↔ macro): an alternative Pareto-improves on the
  status quo iff every agent's CE gain is nonnegative and some agent's is
  positive (given that every agent's CE exists).
* `welfare_criteria_disagree`: the utilitarian sum of utility gains depends
  on the cardinal representations (an agent-specific increasing transform
  flips its sign while every CE is unchanged), and a positive sum of CE gains
  does not imply a Pareto improvement. Beyond unanimity, aggregate CE
  measures and utilitarian welfare are different criteria.
* `logUtility_scale`, `isCE_log`, `strictMonoOn_log`: with time-separable
  log utility `∑ β_t log c_t`, scaling every period's consumption adds
  `B log (1 + λ)` (`B = ∑ β_t`), and the CE is `exp ((v - w 0) / B) - 1`;
  `isCE_logUtility` states it for the utility sum itself.
* `crraUtility_scale`, `strictMonoOn_crra`, `isCE_crra`, `isCE_crraUtility`:
  with power utility `∑ a_t c_tᵏ` (the CRRA factor `1/(1-γ)` folded into
  `a_t`) and positive consumption, scaling multiplies utility by `(1 + λ)ᵏ`;
  utility increases in the scaling when `k · w 0 > 0`, and the CE is
  `(v / w 0)^{1/k} - 1` when `v / w 0 > 0`.
* `pstar_iff_ce`, `pstar_status_quo_iff`: in the standard special case of
  Bernheim–Rangel's framework, where choices are frame-independent and
  maximize `u` (so `P*` is the revealed strict preference), `y` is
  unambiguously chosen over the status quo scaled by `1 + μ` iff `μ` is below
  the CE; in particular `y P* (status quo)` iff the CE gain is positive.

**Scope.** The scaling path `λ ↦ s λ` is a primitive (uniform scaling of
every good and period, as in Lucas). The CE is measured relative to the
status quo: a proportional, quantity-based analogue of equivalent variation.
When preferences are homothetic and the status-quo bundle is optimal at
status-quo prices, `λ` times status-quo expenditure equals money-metric EV. The
log and power formulas use a finite horizon `Fin T`; Lucas's
infinite-horizon setting is not formalized. With frame-dependent choices a
CE need not be defined; this file proves no CE bounds for that case (see
`frame_ambiguity` in `Behavioral/ChoiceWelfare` for the incompleteness of
`P*`). No aggregation of CE gains into a social welfare function is
endorsed.
-/
module

public import EconLean.Behavioral.ChoiceWelfare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace Econ
namespace CEWelfare

open Set Real Finset

/-- `l` is the **consumption-equivalent** gain of reaching utility `v`, when
`w l` is the utility of the status quo with consumption scaled by `1 + l`. -/
def IsCE (w : ℝ → ℝ) (v l : ℝ) : Prop := -1 < l ∧ w l = v

variable {w : ℝ → ℝ} {v l l' : ℝ}

/-- The CE is unique when utility strictly increases with the scaling. -/
theorem isCE_unique (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) (h' : IsCE w v l') :
    l = l' :=
  hw.injOn h.1 h'.1 (h.2.trans h'.2.symm)

/-- The CE exists when `w` is continuous and `v` lies between two scaled
utilities. -/
theorem exists_isCE (hc : ContinuousOn w (Ioi (-1))) {a b : ℝ} (ha : -1 < a) (hab : a ≤ b)
    (hv : v ∈ Icc (w a) (w b)) : ∃ l ∈ Icc a b, IsCE w v l := by
  have hsub : Icc a b ⊆ Ioi (-1) := fun x hx => lt_of_lt_of_le ha hx.1
  obtain ⟨l, hl, hwl⟩ := intermediate_value_Icc hab (hc.mono hsub) hv
  exact ⟨l, hl, hsub hl, hwl⟩

/-- **Nonnegative CE iff weakly better.** -/
theorem isCE_nonneg_iff (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) :
    0 ≤ l ↔ w 0 ≤ v := by
  rw [← h.2, hw.le_iff_le (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num) h.1]

/-- **Positive CE iff strictly better.** -/
theorem isCE_pos_iff (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) :
    0 < l ↔ w 0 < v := by
  rw [← h.2, hw.lt_iff_lt (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num) h.1]

/-- **The CE is ordinal**: a transformation of utility that is injective on
the relevant values (the target `v` and the scaled utilities `w λ`, `λ > -1`)
leaves it unchanged. A strictly increasing transformation there, e.g. `log`
of positive utilities, preserves the preference as well. -/
theorem isCE_comp_iff {f : ℝ → ℝ} (hf : Set.InjOn f (insert v (w '' Ioi (-1)))) :
    IsCE (f ∘ w) (f v) l ↔ IsCE w v l := by
  simp only [IsCE, Function.comp_apply]
  refine and_congr_right fun hl => ⟨fun h => hf (mem_insert_of_mem _ ⟨l, hl, rfl⟩)
    (mem_insert _ _) h, fun h => by rw [h]⟩

/-- `v` weakly improves on `u0` for everyone and strictly for someone. -/
def ParetoImproves {ι : Type*} (u0 v : ι → ℝ) : Prop :=
  (∀ i, u0 i ≤ v i) ∧ ∃ i, u0 i < v i

/-- **Pareto ↔ unanimous CE gains** (micro ↔ macro). An alternative giving
agent `i` utility `v i` Pareto-improves on the status quo (utilities
`w i 0`) iff every CE gain is nonnegative and some CE gain is positive. -/
theorem pareto_iff_ce {ι : Type*} {w : ι → ℝ → ℝ} {v l : ι → ℝ}
    (hw : ∀ i, StrictMonoOn (w i) (Ioi (-1))) (h : ∀ i, IsCE (w i) (v i) (l i)) :
    ParetoImproves (fun i => w i 0) v ↔ (∀ i, 0 ≤ l i) ∧ ∃ i, 0 < l i := by
  simp only [ParetoImproves, fun i => isCE_nonneg_iff (hw i) (h i),
    fun i => isCE_pos_iff (hw i) (h i)]

/-- **Beyond unanimity, the criteria disagree.** There are two agents for
which (for example, with CE gains `1` and `-1/2`) the utilitarian sum of utility gains is positive in one
cardinal representation and negative after an increasing transform of agent
0's utility (`t ↦ t/4`, agent 1's left unchanged), while every CE gain
is unchanged (the conjunct on transformed CEs is an instance of
`isCE_comp_iff`, recorded for readability); and the sum of CE
gains is positive although the change is not a Pareto improvement. -/
theorem welfare_criteria_disagree :
    ∃ (w : Fin 2 → ℝ → ℝ) (v l : Fin 2 → ℝ) (F : Fin 2 → ℝ → ℝ),
      (∀ i, StrictMonoOn (w i) (Ioi (-1))) ∧ (∀ i, StrictMono (F i)) ∧
      (∀ i, IsCE (w i) (v i) (l i)) ∧ (∀ i, IsCE (F i ∘ w i) (F i (v i)) (l i)) ∧
      0 < ∑ i, (v i - w i 0) ∧ ∑ i, (F i (v i) - F i (w i 0)) < 0 ∧
      0 < ∑ i, l i ∧ ¬ ParetoImproves (fun i => w i 0) v := by
  have hF : ∀ i, StrictMono (![fun t : ℝ => t / 4, id] i) := by
    intro i; fin_cases i
    · exact fun a b h => by simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
    · exact strictMono_id
  have hce : ∀ i, IsCE (fun t : ℝ => t) (![1, -1 / 2] i) (![1, -1 / 2] i) := by
    intro i; fin_cases i <;> refine ⟨?_, rfl⟩ <;> norm_num
  refine ⟨fun _ t => t, ![1, -1 / 2], ![1, -1 / 2], ![fun t => t / 4, id],
    fun _ => strictMono_id.strictMonoOn _, hF, hce,
    fun i => (isCE_comp_iff ((hF i).injective.injOn)).2 (hce i), ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · rintro ⟨h, -⟩
    have := h 1
    norm_num at this

/-- **Log utility scales additively.** Scaling every period's consumption by
`1 + l > 0` adds `(∑ β_t) log (1 + l)` to `∑ β_t log c_t`. -/
theorem logUtility_scale {T : ℕ} (β c : Fin T → ℝ) (hc : ∀ t, 0 < c t) {l : ℝ} (hl : -1 < l) :
    ∑ t, β t * log ((1 + l) * c t) = ∑ t, β t * log (c t) + (∑ t, β t) * log (1 + l) := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [log_mul (by linarith) (hc t).ne']
  ring

/-- With `w l = w0 + B log (1 + l)`, `B > 0`, utility strictly increases in
the scaling. -/
theorem strictMonoOn_log {B w0 : ℝ} (hB : 0 < B)
    (hw : ∀ l, -1 < l → w l = w0 + B * log (1 + l)) : StrictMonoOn w (Ioi (-1)) := by
  intro a ha b hb hab
  rw [hw a ha, hw b hb]
  have ha' : (0 : ℝ) < 1 + a := by have := mem_Ioi.1 ha; linarith
  have := log_lt_log ha' (by linarith : 1 + a < 1 + b)
  nlinarith

/-- **CE under log utility**: `λ = exp ((v - w0) / B) - 1`. -/
theorem isCE_log {B w0 : ℝ} (hB : 0 < B) (hw : ∀ l, -1 < l → w l = w0 + B * log (1 + l)) :
    IsCE w v (exp ((v - w0) / B) - 1) := by
  have h1 : -1 < exp ((v - w0) / B) - 1 := by linarith [exp_pos ((v - w0) / B)]
  refine ⟨h1, ?_⟩
  rw [hw _ h1, add_sub_cancel, log_exp]
  field_simp
  ring

/-- **Power utility scales multiplicatively.** Scaling every period's
consumption by `1 + l > 0` multiplies `∑ a_t c_tᵏ` by `(1 + l)ᵏ`. -/
theorem crraUtility_scale {T : ℕ} (a c : Fin T → ℝ) (hc : ∀ t, 0 < c t) (k : ℝ) {l : ℝ}
    (hl : -1 < l) : ∑ t, a t * ((1 + l) * c t) ^ k = (1 + l) ^ k * ∑ t, a t * c t ^ k := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_rpow (by linarith) (hc t).le]
  ring

/-- With `w l = (1 + l)ᵏ w0` and `k · w0 > 0` (e.g. CRRA: `k = 1 - γ` and
utility of the sign of `1 - γ`), utility strictly increases in the scaling. -/
theorem strictMonoOn_crra {k w0 : ℝ} (hk : 0 < k * w0)
    (hw : ∀ l, -1 < l → w l = (1 + l) ^ k * w0) : StrictMonoOn w (Ioi (-1)) := by
  intro a ha b hb hab
  rw [hw a ha, hw b hb]
  have ha' : (0 : ℝ) < 1 + a := by have := mem_Ioi.1 ha; linarith
  have hab' : 1 + a < 1 + b := by linarith
  rcases lt_or_gt_of_ne (show k ≠ 0 by rintro rfl; simp at hk) with hkn | hkp
  · have hw0 : w0 < 0 := by nlinarith
    have := rpow_lt_rpow_of_neg ha' hab' hkn
    nlinarith
  · have hw0 : 0 < w0 := by nlinarith
    have := rpow_lt_rpow ha'.le hab' hkp
    nlinarith

/-- **CE under power utility**: with `w l = (1 + l)ᵏ w0`, `k ≠ 0` and
`v / w0 > 0`, `λ = (v / w0)^{1/k} - 1`. -/
theorem isCE_crra {k w0 : ℝ} (hk : k ≠ 0) (hv : 0 < v / w0)
    (hw : ∀ l, -1 < l → w l = (1 + l) ^ k * w0) : IsCE w v ((v / w0) ^ k⁻¹ - 1) := by
  have h1 : -1 < (v / w0) ^ k⁻¹ - 1 := by linarith [rpow_pos_of_pos hv k⁻¹]
  have hw0 : w0 ≠ 0 := by rintro rfl; simp at hv
  refine ⟨h1, ?_⟩
  rw [hw _ h1, add_sub_cancel, rpow_inv_rpow hv.le hk, div_mul_cancel₀ _ hw0]

/-- **CE for a log-utility consumption stream.** With `B = ∑ β_t > 0` and
positive consumption, the CE of reaching `v` from `∑ β_t log c_t` is
`exp ((v - ∑ β_t log c_t) / B) - 1`. -/
theorem isCE_logUtility {T : ℕ} (β c : Fin T → ℝ) (hc : ∀ t, 0 < c t) (hB : 0 < ∑ t, β t)
    (v : ℝ) :
    IsCE (fun l => ∑ t, β t * log ((1 + l) * c t)) v
      (exp ((v - ∑ t, β t * log (c t)) / ∑ t, β t) - 1) :=
  isCE_log hB fun l hl => by rw [logUtility_scale β c hc hl, mul_comm]

/-- **CE for a power-utility consumption stream.** With `k ≠ 0`, positive
consumption and `v / ∑ a_t c_tᵏ > 0`, the CE is `(v / ∑ a_t c_tᵏ)^{1/k} - 1`. -/
theorem isCE_crraUtility {T : ℕ} (a c : Fin T → ℝ) (hc : ∀ t, 0 < c t) {k : ℝ} (hk : k ≠ 0)
    {v : ℝ} (hv : 0 < v / ∑ t, a t * c t ^ k) :
    IsCE (fun l => ∑ t, a t * ((1 + l) * c t) ^ k) v
      ((v / ∑ t, a t * c t ^ k) ^ k⁻¹ - 1) :=
  isCE_crra hk hv fun _ hl => crraUtility_scale a c hc k hl

/-- **Unambiguous choice and the CE.** In the standard special case of
Bernheim–Rangel's framework, where choices are frame-independent and maximize
`u` (so `P*` is the revealed strict preference), and `s μ` is the status quo scaled by
`1 + μ`, then `y` is unambiguously chosen over `s μ` iff `μ` is below the CE
gain of `y`. -/
theorem pstar_iff_ce {X G : Type*} [DecidableEq X] (D : ChoiceWelfare.Data X G) (hR : D.Rich)
    {u : X → ℝ} (hC : ∀ g, D.C g = {x | x ∈ D.menu g ∧ ∀ y ∈ D.menu g, u y ≤ u x})
    (s : ℝ → X) (hw : StrictMonoOn (u ∘ s) (Ioi (-1))) {y : X} (h : IsCE (u ∘ s) (u y) l)
    {μ : ℝ} (hμ : -1 < μ) : D.Pstar y (s μ) ↔ μ < l := by
  rw [D.pstar_iff_of_utility hR hC, ← h.2]
  exact hw.lt_iff_lt hμ h.1

/-- In particular, `y` is unambiguously chosen over the status quo iff its CE
gain is positive. -/
theorem pstar_status_quo_iff {X G : Type*} [DecidableEq X] (D : ChoiceWelfare.Data X G)
    (hR : D.Rich) {u : X → ℝ}
    (hC : ∀ g, D.C g = {x | x ∈ D.menu g ∧ ∀ y ∈ D.menu g, u y ≤ u x})
    (s : ℝ → X) (hw : StrictMonoOn (u ∘ s) (Ioi (-1))) {y : X} (h : IsCE (u ∘ s) (u y) l) :
    D.Pstar y (s 0) ↔ 0 < l :=
  pstar_iff_ce D hR hC s hw h (by norm_num)

end CEWelfare
end Econ
