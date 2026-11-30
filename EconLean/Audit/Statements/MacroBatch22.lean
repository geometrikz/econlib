/-
# Frozen statements: forward guidance and THANK with idiosyncratic risk

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch22.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.NK.ForwardGuidance
public import EconLean.Macro.NK.THANKRisk

@[expose] public section

namespace Econ.Audit

open Econ.ForwardGuidance

theorem frozen_fgpuzzle_isSol_news_iff (M σ r : ℝ) (T : ℕ) (c : ℕ → ℝ) :
    ((∀ t, c t = M * c (t + 1) - σ * news T r t) ∧ ∃ N, ∀ t, N ≤ t → c t = 0) ↔
      c = fun t => if t ≤ T then -σ * r * M ^ (T - t) else 0 :=
  isSol_news_iff M σ r T c

theorem frozen_fgpuzzle_conv_unique {M : ℝ} (hM : |M| ≤ 1) (σ r : ℝ) (T : ℕ) (c : ℕ → ℝ) :
    ((∀ t, c t = M * c (t + 1) - σ * news T r t) ∧ Filter.Tendsto c Filter.atTop (nhds 0)) ↔
      c = response M σ r T :=
  isSolConv_news_iff hM σ r T c

theorem frozen_fgpuzzle_indeterminate {M : ℝ} (hM : 1 < M) (σ r : ℝ) (T : ℕ) (k : ℝ) :
    IsSolConv M σ (news T r) (fun t => response M σ r T t + k * M⁻¹ ^ t) ∧
      (k ≠ 0 → (fun t => response M σ r T t + k * M⁻¹ ^ t) ≠ response M σ r T) :=
  indeterminate hM σ r T k

theorem frozen_fgpuzzle_puzzle {σ r : ℝ} {T : ℕ} {c : ℕ → ℝ} (h : IsSol 1 σ (news T r) c) :
    c 0 = -σ * r :=
  puzzle h

theorem frozen_fgpuzzle_cumulative_unbounded {σ r : ℝ} (hσr : σ * r ≠ 0) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol 1 σ (news T r) (c T)) :
    Filter.Tendsto (fun T => |∑ t ∈ Finset.range (T + 1), c T t|) Filter.atTop Filter.atTop :=
  cumulative_unbounded hσr hc

theorem frozen_fgpuzzle_cumulative_tendsto {M σ r : ℝ} (hM : |M| < 1) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol M σ (news T r) (c T)) :
    Filter.Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), c T t) Filter.atTop
      (nhds (-σ * r / (1 - M))) :=
  cumulative_tendsto hM hc

theorem frozen_fgpuzzle_impact_strictAnti {M σ r : ℝ} (hM0 : M ≠ 0) (hM1 : |M| < 1) (hσr : σ * r ≠ 0)
    {T T' : ℕ} (hT : T < T') {c c' : ℕ → ℝ} (h : IsSol M σ (news T r) c)
    (h' : IsSol M σ (news T' r) c') : |c' 0| < |c 0| :=
  impact_strictAnti hM0 hM1 hσr hT h h'

theorem frozen_fgpuzzle_impact_tendsto_zero {M σ r : ℝ} (hM : |M| < 1) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol M σ (news T r) (c T)) :
    Filter.Tendsto (fun T => c T 0) Filter.atTop (nhds 0) :=
  impact_tendsto_zero hM hc

theorem frozen_thankrisk_aggregate_IS (P : Econ.THANKRisk.Params) {y cS cH r : ℕ → ℝ}
    (h : P.IsEq y cS cH r) (t : ℕ) :
    y t = (1 + (P.χ - 1) * (1 - P.s) / (1 - P.lam * P.χ)) * y (t + 1) -
      P.σ * (1 - P.lam) / (1 - P.lam * P.χ) * r t := by
  rw [← P.δ_eq]; exact P.aggregate_IS h t

theorem frozen_thankrisk_compounding_iff (P : Econ.THANKRisk.Params) (hs : P.s < 1) :
    1 < P.δ ↔ 1 < P.χ :=
  P.compounding_iff hs

theorem frozen_thankrisk_discounting_iff (P : Econ.THANKRisk.Params) (hs : P.s < 1) :
    P.δ < 1 ↔ P.χ < 1 :=
  P.discounting_iff hs

theorem frozen_thankrisk_σ'_gt_iff (P : Econ.THANKRisk.Params) (hl : 0 < P.lam) :
    P.σ < P.σ' ↔ 1 < P.χ :=
  P.σ'_gt_iff hl

theorem frozen_thankrisk_conv_unique (P : Econ.THANKRisk.Params) (hχ0 : 0 ≤ P.χ) (hχ : P.χ ≤ 1)
    {y cS cH : ℕ → ℝ} {T : ℕ} {r : ℝ} (h : P.IsEq y cS cH (news T r))
    (hy : Filter.Tendsto y Filter.atTop (nhds 0)) : y = response P.δ P.σ' r T :=
  P.conv_unique hχ0 hχ h hy

theorem frozen_thankrisk_fg_resolved (P : Econ.THANKRisk.Params) (hs : P.s < 1) (hχ0 : 0 ≤ P.χ)
    (hχ : P.χ < 1) {r : ℝ} (hr : r ≠ 0) {T T' : ℕ} (hT : T < T') {y y' cS cS' cH cH' : ℕ → ℝ}
    (h : P.IsEq y cS cH (news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0)
    (h' : P.IsEq y' cS' cH' (news T' r)) (hN' : ∃ N, ∀ t, N ≤ t → y' t = 0) :
    |y' 0| < |y 0| :=
  P.fg_resolved hs hχ0 hχ hr hT h hN h' hN'

theorem frozen_thankrisk_fg_aggravated (P : Econ.THANKRisk.Params) (hs : P.s < 1) (hχ : 1 < P.χ)
    {r : ℝ} (hr : r ≠ 0) {T T' : ℕ} (hT : T < T') {y y' cS cS' cH cH' : ℕ → ℝ}
    (h : P.IsEq y cS cH (news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0)
    (h' : P.IsEq y' cS' cH' (news T' r)) (hN' : ∃ N, ∀ t, N ≤ t → y' t = 0) :
    |y 0| < |y' 0| :=
  P.fg_aggravated hs hχ hr hT h hN h' hN'

end Econ.Audit
