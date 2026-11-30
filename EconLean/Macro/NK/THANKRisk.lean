/-
# THANK with idiosyncratic risk: discounting, compounding and forward guidance

Bilbiie (2025), "Monetary Policy and Heterogeneity: An Analytical
Framework", REStud, §2–3 (the aggregate Euler equation
`y_t = δ E_t y_{t+1} − σ(1−λ)/(1−λχ) r_t` with
`δ = 1 + (χ − 1)(1 − s)/(1 − λχ)`); Bilbiie (2020), "The New Keynesian
Cross", JME; McKay, Nakamura and Steinsson (2016) for the forward-guidance
application.

**Setting.** A mass `λ ∈ [0, 1)` of hand-to-mouth households consumes its
income, `c^H_t = χ y_t`, where `χ` is the elasticity of hand-to-mouth
income to aggregate income. Savers face the risk of becoming hand-to-mouth
next period: they stay savers with probability `s ∈ (0, 1]`, so their Euler
equation is `c^S_t = s c^S_{t+1} + (1 − s) c^H_{t+1} − σ r_t`
(perfect-foresight aggregates of the log-linear model). Goods markets
clear, `y_t = λ c^H_t + (1 − λ) c^S_t` (`IsEq`), and `λχ < 1`. Bilbiie's
λ is the stationary hand-to-mouth mass `(1 − s)/(2 − s − h)` with `h ∈ [0, 1]`
the probability of staying hand-to-mouth; we impose the implied consistency
condition `1 − s ≤ λ(2 − s)` (`hcons`) and otherwise treat `λ` as free.

**Results.**
* `cS_eq`: `c^S_t = (1 − λχ)/(1 − λ) · y_t`.
* `σ'_gt_iff`: the contemporaneous (NK-cross) amplification `σ' > σ` holds
  iff `χ > 1` (for `λ > 0`), also without risk.
* `aggregate_IS`: aggregate output follows
  `y_t = δ y_{t+1} − σ' r_t` with `δ = s + (1 − s) χ(1 − λ)/(1 − λχ)` and
  `σ' = σ(1 − λ)/(1 − λχ)`; `δ_eq` gives Bilbiie's form
  `δ = 1 + (χ − 1)(1 − s)/(1 − λχ)`.
* `compounding_iff`, `discounting_iff`: with risk (`s < 1`), `δ > 1` iff
  `χ > 1` (countercyclical inequality, compounding) and `δ < 1` iff `χ < 1`
  (procyclical inequality, discounting); `δ_no_risk`: `δ = 1` when `s = 1`.
* `isSol_forwardGuidance`, `fg_impact`: aggregate output after
  forward-guidance news solves the discounted Euler equation of
  `ForwardGuidance` with `M = δ`, so `y_0 = −σ' r δ^T`.
* `fg_aggravated`: with `χ > 1`, along the minimum-state (eventually
  zero) solution the impact grows with the horizon; but `indeterminate_of_compounding`:
  convergence alone does not pin down the equilibrium then (Bilbiie's
  indeterminacy under a real-rate peg with compounding).
* `fg_resolved`: with `0 ≤ χ < 1` (hand-to-mouth income moving with, but
  less than, aggregate income) impact shrinks with the horizon, and
  `conv_unique` (for `0 ≤ χ ≤ 1`): the convergent equilibrium is unique.
* `exists_eq`: equilibria after news, back at steady state after `T`,
  exist at every horizon (non-vacuity).

**Deviations.** Perfect-foresight aggregates of the log-linear model;
`χ` is reduced form (Bilbiie derives `χ = 1 + φ(1 − τ^D/λ)` from fiscal
redistribution of profits); demand block only (no Phillips curve).
-/
module

public import EconLean.Macro.NK.ForwardGuidance

@[expose] public section

noncomputable section

namespace Econ
namespace THANKRisk

/-- Parameters. -/
structure Params where
  lam : ℝ
  χ : ℝ
  s : ℝ
  σ : ℝ
  hlam0 : 0 ≤ lam
  hlam1 : lam < 1
  hlχ : lam * χ < 1
  hs0 : 0 < s
  hs1 : s ≤ 1
  hσ : 0 < σ
  hcons : 1 - s ≤ lam * (2 - s)

namespace Params

variable (P : Params)

/-- Equilibrium paths. -/
def IsEq (y cS cH r : ℕ → ℝ) : Prop :=
  (∀ t, cH t = P.χ * y t) ∧ (∀ t, y t = P.lam * cH t + (1 - P.lam) * cS t) ∧
    ∀ t, cS t = P.s * cS (t + 1) + (1 - P.s) * cH (t + 1) - P.σ * r t

/-- The aggregate discount (`< 1`) or compounding (`> 1`) factor. -/
def δ : ℝ := P.s + (1 - P.s) * (P.χ * (1 - P.lam) / (1 - P.lam * P.χ))

/-- The aggregate interest elasticity. -/
def σ' : ℝ := P.σ * (1 - P.lam) / (1 - P.lam * P.χ)

theorem one_sub_pos : 0 < 1 - P.lam * P.χ := by linarith [P.hlχ]

theorem σ'_pos : 0 < P.σ' :=
  div_pos (mul_pos P.hσ (by linarith [P.hlam1])) P.one_sub_pos

theorem cS_eq {y cS cH r : ℕ → ℝ} (h : P.IsEq y cS cH r) (t : ℕ) :
    cS t = (1 - P.lam * P.χ) / (1 - P.lam) * y t := by
  have h1 : 1 - P.lam ≠ 0 := by linarith [P.hlam1]
  have e := h.2.1 t
  rw [h.1 t] at e
  field_simp
  linarith

theorem δ_mul : P.δ * (1 - P.lam * P.χ) =
    P.s * (1 - P.lam * P.χ) + (1 - P.s) * (P.χ * (1 - P.lam)) := by
  unfold δ; rw [add_mul, mul_assoc, div_mul_cancel₀ _ P.one_sub_pos.ne']

theorem σ'_mul : P.σ' * (1 - P.lam * P.χ) = P.σ * (1 - P.lam) := by
  unfold σ'; rw [div_mul_cancel₀ _ P.one_sub_pos.ne']

/-- **The aggregate Euler equation.** -/
theorem aggregate_IS {y cS cH r : ℕ → ℝ} (h : P.IsEq y cS cH r) (t : ℕ) :
    y t = P.δ * y (t + 1) - P.σ' * r t := by
  have h1 : 1 - P.lam ≠ 0 := by linarith [P.hlam1]
  have h2 := P.one_sub_pos.ne'
  have e := h.2.2 t
  rw [P.cS_eq h t, P.cS_eq h (t + 1), h.1 (t + 1)] at e
  have e' : (1 - P.lam * P.χ) * y t = (P.s * (1 - P.lam * P.χ) + (1 - P.s) * (P.χ * (1 - P.lam)))
      * y (t + 1) - P.σ * (1 - P.lam) * r t := by
    field_simp at e; linear_combination e
  apply mul_right_cancel₀ h2
  linear_combination e' - y (t + 1) * P.δ_mul + r t * P.σ'_mul

/-- **Bilbiie's form** of the aggregate factor. -/
theorem δ_eq : P.δ = 1 + (P.χ - 1) * (1 - P.s) / (1 - P.lam * P.χ) := by
  have h2 := P.one_sub_pos.ne'
  apply mul_right_cancel₀ h2
  rw [P.δ_mul, add_mul, div_mul_cancel₀ _ h2]; ring

/-- Without idiosyncratic risk there is neither discounting nor compounding. -/
theorem δ_no_risk (h : P.s = 1) : P.δ = 1 := by
  rw [δ_eq, h]; simp

/-- **Compounding iff countercyclical inequality.** -/
theorem compounding_iff (hs : P.s < 1) : 1 < P.δ ↔ 1 < P.χ := by
  have h2 := P.one_sub_pos.ne'
  rw [δ_eq, lt_add_iff_pos_right]
  constructor
  · intro h
    have hn : 0 < (P.χ - 1) * (1 - P.s) := by
      have := mul_pos h P.one_sub_pos; rwa [div_mul_cancel₀ _ h2] at this
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - P.χ) (by linarith : (0:ℝ) ≤ 1 - P.s)]
  · intro h; exact div_pos (mul_pos (by linarith) (by linarith)) P.one_sub_pos

/-- **Discounting iff procyclical inequality.** -/
theorem discounting_iff (hs : P.s < 1) : P.δ < 1 ↔ P.χ < 1 := by
  have h2 := P.one_sub_pos.ne'
  rw [δ_eq, add_lt_iff_neg_left]
  constructor
  · intro h
    have hn : (P.χ - 1) * (1 - P.s) < 0 := by
      have := mul_neg_of_neg_of_pos h P.one_sub_pos; rwa [div_mul_cancel₀ _ h2] at this
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ P.χ - 1) (by linarith : (0:ℝ) ≤ 1 - P.s)]
  · intro h
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      P.one_sub_pos

theorem δ_pos (hχ : 0 ≤ P.χ) : 0 < P.δ := by
  have h1 : 0 ≤ P.χ * (1 - P.lam) / (1 - P.lam * P.χ) :=
    div_nonneg (mul_nonneg hχ (by linarith [P.hlam1])) P.one_sub_pos.le
  unfold δ
  nlinarith [P.hs0, P.hs1]

/-- **Bridge to forward guidance**: aggregate output solves the discounted
Euler equation with `M = δ` and elasticity `σ'`. -/
theorem isSol_forwardGuidance {y cS cH : ℕ → ℝ} {T : ℕ} {r : ℝ}
    (h : P.IsEq y cS cH (ForwardGuidance.news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0) :
    ForwardGuidance.IsSol P.δ P.σ' (ForwardGuidance.news T r) y :=
  ⟨P.aggregate_IS h, hN⟩

theorem fg_impact {y cS cH : ℕ → ℝ} {T : ℕ} {r : ℝ}
    (h : P.IsEq y cS cH (ForwardGuidance.news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0) :
    y 0 = -P.σ' * r * P.δ ^ T :=
  ForwardGuidance.impact (P.isSol_forwardGuidance h hN)

/-- **Countercyclical inequality aggravates the forward-guidance puzzle**
along the minimum-state (eventually zero) solution; see
`indeterminate_of_compounding` for why this is a selection. -/
theorem fg_aggravated (hs : P.s < 1) (hχ : 1 < P.χ) {r : ℝ} (hr : r ≠ 0) {T T' : ℕ}
    (hT : T < T') {y y' cS cS' cH cH' : ℕ → ℝ}
    (h : P.IsEq y cS cH (ForwardGuidance.news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0)
    (h' : P.IsEq y' cS' cH' (ForwardGuidance.news T' r)) (hN' : ∃ N, ∀ t, N ≤ t → y' t = 0) :
    |y 0| < |y' 0| :=
  ForwardGuidance.impact_strictMono ((P.compounding_iff hs).2 hχ)
    (mul_ne_zero P.σ'_pos.ne' hr) hT (P.isSol_forwardGuidance h hN)
    (P.isSol_forwardGuidance h' hN')

/-- **Procyclical inequality resolves the forward-guidance puzzle.** -/
theorem fg_resolved (hs : P.s < 1) (hχ0 : 0 ≤ P.χ) (hχ : P.χ < 1) {r : ℝ} (hr : r ≠ 0)
    {T T' : ℕ} (hT : T < T') {y y' cS cS' cH cH' : ℕ → ℝ}
    (h : P.IsEq y cS cH (ForwardGuidance.news T r)) (hN : ∃ N, ∀ t, N ≤ t → y t = 0)
    (h' : P.IsEq y' cS' cH' (ForwardGuidance.news T' r)) (hN' : ∃ N, ∀ t, N ≤ t → y' t = 0) :
    |y' 0| < |y 0| :=
  ForwardGuidance.impact_strictAnti (P.δ_pos hχ0).ne'
    (by rw [abs_of_pos (P.δ_pos hχ0)]; exact (P.discounting_iff hs).2 hχ)
    (mul_ne_zero P.σ'_pos.ne' hr) hT (P.isSol_forwardGuidance h hN)
    (P.isSol_forwardGuidance h' hN')

/-- **Contemporaneous amplification iff `χ > 1`.** -/
theorem σ'_gt_iff (hl : 0 < P.lam) : P.σ < P.σ' ↔ 1 < P.χ := by
  rw [σ', lt_div_iff₀ P.one_sub_pos]
  have := mul_pos P.hσ hl
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

theorem δ_le_one (hs : P.s ≤ 1) (hχ : P.χ ≤ 1) : P.δ ≤ 1 := by
  rw [δ_eq]
  have : (P.χ - 1) * (1 - P.s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith [div_nonpos_of_nonpos_of_nonneg this P.one_sub_pos.le]

/-- **Uniqueness of the convergent equilibrium** when `0 ≤ χ ≤ 1`. -/
theorem conv_unique (hχ0 : 0 ≤ P.χ) (hχ : P.χ ≤ 1) {y cS cH : ℕ → ℝ} {T : ℕ} {r : ℝ}
    (h : P.IsEq y cS cH (ForwardGuidance.news T r)) (hy : Filter.Tendsto y Filter.atTop (nhds 0)) :
    y = ForwardGuidance.response P.δ P.σ' r T := by
  have hδ : |P.δ| ≤ 1 := by
    rw [abs_of_pos (P.δ_pos hχ0)]; exact P.δ_le_one P.hs1 hχ
  exact (ForwardGuidance.isSolConv_news_iff hδ P.σ' r T y).1 ⟨P.aggregate_IS h, hy⟩

/-- **Indeterminacy under compounding**: with `s < 1` and `χ > 1`, every
`response + k δ^{−t}` is a convergent equilibrium output path. -/
theorem indeterminate_of_compounding (hs : P.s < 1) (hχ : 1 < P.χ) (T : ℕ) (r k : ℝ) :
    let y := fun t => ForwardGuidance.response P.δ P.σ' r T t + k * P.δ⁻¹ ^ t
    P.IsEq y (fun t => (1 - P.lam * P.χ) / (1 - P.lam) * y t) (fun t => P.χ * y t)
      (ForwardGuidance.news T r) ∧ Filter.Tendsto y Filter.atTop (nhds 0) ∧
      (k ≠ 0 → y ≠ ForwardGuidance.response P.δ P.σ' r T) := by
  intro y
  have hI := ForwardGuidance.indeterminate ((P.compounding_iff hs).2 hχ) P.σ' r T k
  have h1 : 1 - P.lam ≠ 0 := by linarith [P.hlam1]
  have h2 := P.one_sub_pos.ne'
  have hy : ∀ t, y t = P.δ * y (t + 1) - P.σ' * ForwardGuidance.news T r t := hI.1.1
  refine ⟨⟨fun t => rfl, fun t => ?_, fun t => ?_⟩, hI.1.2, hI.2⟩
  · field_simp; ring
  · have e2 : (1 - P.lam * P.χ) * y t = (P.s * (1 - P.lam * P.χ) + (1 - P.s) * (P.χ * (1 - P.lam)))
        * y (t + 1) - P.σ * (1 - P.lam) * ForwardGuidance.news T r t := by
      linear_combination (1 - P.lam * P.χ) * hy t + y (t + 1) * P.δ_mul -
        ForwardGuidance.news T r t * P.σ'_mul
    field_simp
    linear_combination e2

/-- **Non-vacuity**: the closed-form response, with `c^H = χ y` and
`c^S = (1 − λχ)/(1 − λ) y`, is an equilibrium after news at any horizon. -/
theorem exists_eq (T : ℕ) (r : ℝ) :
    let y := ForwardGuidance.response P.δ P.σ' r T
    P.IsEq y (fun t => (1 - P.lam * P.χ) / (1 - P.lam) * y t) (fun t => P.χ * y t)
      (ForwardGuidance.news T r) ∧ ∃ N, ∀ t, N ≤ t → y t = 0 := by
  intro y
  have h1 : 1 - P.lam ≠ 0 := by linarith [P.hlam1]
  have h2 := P.one_sub_pos.ne'
  have hy : ∀ t, y t = P.δ * y (t + 1) - P.σ' * ForwardGuidance.news T r t :=
    (ForwardGuidance.response_isSol P.δ P.σ' r T).1
  refine ⟨⟨fun t => rfl, fun t => ?_, fun t => ?_⟩, (ForwardGuidance.response_isSol P.δ P.σ' r T).2⟩
  · field_simp; ring
  · have e2 : (1 - P.lam * P.χ) * y t = (P.s * (1 - P.lam * P.χ) + (1 - P.s) * (P.χ * (1 - P.lam)))
        * y (t + 1) - P.σ * (1 - P.lam) * ForwardGuidance.news T r t := by
      linear_combination (1 - P.lam * P.χ) * hy t + y (t + 1) * P.δ_mul -
        ForwardGuidance.news T r t * P.σ'_mul
    field_simp
    linear_combination e2

end Params
end THANKRisk
end Econ

end
