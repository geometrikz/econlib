/-
# Frozen statements: consumption-equivalent welfare across fields (bridge B10)

Headline statements of `Bridges/Welfare/ConsumptionEquivalent.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-ce-welfare.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
-/
module

public import EconLean.Bridges.Welfare.ConsumptionEquivalent

@[expose] public section

namespace Econ.Audit

open Set Real Finset Econ.CEWelfare

variable {w : ℝ → ℝ} {v l l' : ℝ}

/-- Pins the definition of the consumption equivalent. -/
theorem frozen_cew_isCE_def : IsCE w v l ↔ -1 < l ∧ w l = v := Iff.rfl

/-- Pins the definition of a Pareto improvement. -/
theorem frozen_cew_paretoImproves_def {ι : Type*} (u0 v : ι → ℝ) :
    ParetoImproves u0 v ↔ (∀ i, u0 i ≤ v i) ∧ ∃ i, u0 i < v i := Iff.rfl

theorem frozen_cew_isCE_unique (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) (h' : IsCE w v l') :
    l = l' :=
  isCE_unique hw h h'

theorem frozen_cew_exists_isCE (hc : ContinuousOn w (Ioi (-1))) {a b : ℝ} (ha : -1 < a) (hab : a ≤ b)
    (hv : v ∈ Icc (w a) (w b)) : ∃ l ∈ Icc a b, IsCE w v l :=
  exists_isCE hc ha hab hv

theorem frozen_cew_isCE_nonneg_iff (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) :
    0 ≤ l ↔ w 0 ≤ v :=
  isCE_nonneg_iff hw h

theorem frozen_cew_isCE_pos_iff (hw : StrictMonoOn w (Ioi (-1))) (h : IsCE w v l) :
    0 < l ↔ w 0 < v :=
  isCE_pos_iff hw h

theorem frozen_cew_isCE_comp_iff {f : ℝ → ℝ} (hf : Set.InjOn f (insert v (w '' Ioi (-1)))) :
    IsCE (f ∘ w) (f v) l ↔ IsCE w v l :=
  isCE_comp_iff hf

theorem frozen_cew_pareto_iff_ce {ι : Type*} {w : ι → ℝ → ℝ} {v l : ι → ℝ}
    (hw : ∀ i, StrictMonoOn (w i) (Ioi (-1))) (h : ∀ i, IsCE (w i) (v i) (l i)) :
    ParetoImproves (fun i => w i 0) v ↔ (∀ i, 0 ≤ l i) ∧ ∃ i, 0 < l i :=
  pareto_iff_ce hw h

theorem frozen_cew_welfare_criteria_disagree :
    ∃ (w : Fin 2 → ℝ → ℝ) (v l : Fin 2 → ℝ) (F : Fin 2 → ℝ → ℝ),
      (∀ i, StrictMonoOn (w i) (Ioi (-1))) ∧ (∀ i, StrictMono (F i)) ∧
      (∀ i, IsCE (w i) (v i) (l i)) ∧ (∀ i, IsCE (F i ∘ w i) (F i (v i)) (l i)) ∧
      0 < ∑ i, (v i - w i 0) ∧ ∑ i, (F i (v i) - F i (w i 0)) < 0 ∧
      0 < ∑ i, l i ∧ ¬ ParetoImproves (fun i => w i 0) v :=
  welfare_criteria_disagree

theorem frozen_cew_logUtility_scale {T : ℕ} (β c : Fin T → ℝ) (hc : ∀ t, 0 < c t) {l : ℝ} (hl : -1 < l) :
    ∑ t, β t * log ((1 + l) * c t) = ∑ t, β t * log (c t) + (∑ t, β t) * log (1 + l) :=
  logUtility_scale β c hc hl

theorem frozen_cew_strictMonoOn_log {B w0 : ℝ} (hB : 0 < B)
    (hw : ∀ l, -1 < l → w l = w0 + B * log (1 + l)) : StrictMonoOn w (Ioi (-1)) :=
  strictMonoOn_log hB hw

theorem frozen_cew_isCE_log {B w0 : ℝ} (hB : 0 < B) (hw : ∀ l, -1 < l → w l = w0 + B * log (1 + l)) :
    IsCE w v (exp ((v - w0) / B) - 1) :=
  isCE_log hB hw

theorem frozen_cew_crraUtility_scale {T : ℕ} (a c : Fin T → ℝ) (hc : ∀ t, 0 < c t) (k : ℝ) {l : ℝ}
    (hl : -1 < l) : ∑ t, a t * ((1 + l) * c t) ^ k = (1 + l) ^ k * ∑ t, a t * c t ^ k :=
  crraUtility_scale a c hc k hl

theorem frozen_cew_strictMonoOn_crra {k w0 : ℝ} (hk : 0 < k * w0)
    (hw : ∀ l, -1 < l → w l = (1 + l) ^ k * w0) : StrictMonoOn w (Ioi (-1)) :=
  strictMonoOn_crra hk hw

theorem frozen_cew_isCE_crra {k w0 : ℝ} (hk : k ≠ 0) (hv : 0 < v / w0)
    (hw : ∀ l, -1 < l → w l = (1 + l) ^ k * w0) : IsCE w v ((v / w0) ^ k⁻¹ - 1) :=
  isCE_crra hk hv hw

theorem frozen_cew_isCE_logUtility {T : ℕ} (β c : Fin T → ℝ) (hc : ∀ t, 0 < c t) (hB : 0 < ∑ t, β t)
    (v : ℝ) :
    IsCE (fun l => ∑ t, β t * log ((1 + l) * c t)) v
      (exp ((v - ∑ t, β t * log (c t)) / ∑ t, β t) - 1) :=
  isCE_logUtility β c hc hB v

theorem frozen_cew_isCE_crraUtility {T : ℕ} (a c : Fin T → ℝ) (hc : ∀ t, 0 < c t) {k : ℝ} (hk : k ≠ 0)
    {v : ℝ} (hv : 0 < v / ∑ t, a t * c t ^ k) :
    IsCE (fun l => ∑ t, a t * ((1 + l) * c t) ^ k) v
      ((v / ∑ t, a t * c t ^ k) ^ k⁻¹ - 1) :=
  isCE_crraUtility a c hc hk hv

theorem frozen_cew_pstar_iff_ce {X G : Type*} [DecidableEq X] (D : ChoiceWelfare.Data X G) (hR : D.Rich)
    {u : X → ℝ} (hC : ∀ g, D.C g = {x | x ∈ D.menu g ∧ ∀ y ∈ D.menu g, u y ≤ u x})
    (s : ℝ → X) (hw : StrictMonoOn (u ∘ s) (Ioi (-1))) {y : X} (h : IsCE (u ∘ s) (u y) l)
    {μ : ℝ} (hμ : -1 < μ) : D.Pstar y (s μ) ↔ μ < l :=
  pstar_iff_ce D hR hC s hw h hμ

theorem frozen_cew_pstar_status_quo_iff {X G : Type*} [DecidableEq X] (D : ChoiceWelfare.Data X G)
    (hR : D.Rich) {u : X → ℝ}
    (hC : ∀ g, D.C g = {x | x ∈ D.menu g ∧ ∀ y ∈ D.menu g, u y ≤ u x})
    (s : ℝ → X) (hw : StrictMonoOn (u ∘ s) (Ioi (-1))) {y : X} (h : IsCE (u ∘ s) (u y) l) :
    D.Pstar y (s 0) ↔ 0 < l :=
  pstar_status_quo_iff D hR hC s hw h

end Econ.Audit
