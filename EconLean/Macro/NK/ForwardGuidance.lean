/-
# The forward-guidance puzzle and discounted Euler equations

Del Negro, Giannoni and Patterson (2023), "The Forward Guidance Puzzle",
JPE Macro; McKay, Nakamura and Steinsson (2016), "The Power of Forward
Guidance Revisited", AER (the puzzle and its incomplete-markets
resolution); McKay, Nakamura and Steinsson (2017), "The Discounted Euler
Equation: A Note", Economica (`c_t = M E_t c_{t+1} − σ r_t`); Angeletos and
Lian (2018), "Forward Guidance without Common Knowledge", AER (incomplete
information acts like discounting); Galí, *Monetary Policy, Inflation, and
the Business Cycle*, ch. 3.

**Setting.** Perfect-foresight log-linear demand block
`c_t = M c_{t+1} − σ r_t`, with `σ` the intertemporal elasticity, real-rate
deviations `r_t`, `M = 1` the standard Euler equation and `M < 1` the
discounted one. Forward guidance at horizon `T` is the news that the real
rate will deviate by `r` at date `T` only (`news T r`). Two selections:
`IsSol` requires the economy to be back at steady state exactly after some
date (the minimum-state-variable selection, a *choice*), `IsSolConv` only
that `c_t → 0`.

**Results.**
* `isSol_news_iff`: under `IsSol` the response is
  `c_t = −σ r M^{T−t}` for `t ≤ T` and `0` afterwards.
* `isSolConv_news_iff`: if `|M| ≤ 1` the same holds under the weaker
  convergence selection, so the selection is innocuous there;
  `indeterminate`: if `M > 1` every `response + k M^{−t}` also converges,
  so with compounding convergence does not pin down the equilibrium and
  `IsSol` is a genuine selection.
* `impact`: on impact `c_0 = −σ r M^T`.
* `puzzle`: with `M = 1` the impact effect is `−σ r` for every horizon (in
  this demand-only block with an exogenous real rate; with a Phillips curve
  the effect even grows with the horizon).
* `cumulative_puzzle`, `cumulative_unbounded`: with `M = 1` the cumulative
  response `Σ_{t ≤ T} c_t = −σ r (T + 1)` grows without bound in `T`;
  `cumulative_discounted`, `cumulative_tendsto`: with `|M| < 1` it is
  `−σ r (1 − M^{T+1})/(1 − M) → −σ r/(1 − M)`, bounded.
* `impact_strictAnti`, `impact_tendsto_zero`: with `0 < |M| < 1` the impact
  effect strictly shrinks with the horizon and vanishes as `T → ∞`;
  `impact_strictMono`: with `M > 1` (compounding) it strictly grows.

**Deviations.** Demand block only (no Phillips curve); real rate taken as
given; `M` is reduced form (MNS derive it from idiosyncratic risk and
borrowing limits, AL from higher-order beliefs).
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace ForwardGuidance

/-- The demand block `c_t = M c_{t+1} − σ r_t` with eventual return to
steady state. -/
def IsSol (M σ : ℝ) (r c : ℕ → ℝ) : Prop :=
  (∀ t, c t = M * c (t + 1) - σ * r t) ∧ ∃ N, ∀ t, N ≤ t → c t = 0

/-- News that the real rate deviates by `r` at date `T` only. -/
def news (T : ℕ) (r : ℝ) (t : ℕ) : ℝ := if t = T then r else 0

/-- The closed-form response to news at horizon `T`. -/
def response (M σ r : ℝ) (T t : ℕ) : ℝ := if t ≤ T then -σ * r * M ^ (T - t) else 0

theorem response_isSol (M σ r : ℝ) (T : ℕ) : IsSol M σ (news T r) (response M σ r T) := by
  refine ⟨fun t => ?_, T + 1, fun t ht => ?_⟩
  · simp only [response, news]
    rcases lt_trichotomy t T with h | h | h
    · have h1 : t + 1 ≤ T := h
      have e : T - t = (T - (t + 1)) + 1 := by omega
      simp only [h.le, h1, h.ne, ite_true, ite_false, e, pow_succ]; ring
    · subst h; simp
    · have a1 : ¬ t ≤ T := by omega
      have a2 : ¬ t + 1 ≤ T := by omega
      simp only [a1, a2, h.ne', ite_false]; ring
  · have a1 : ¬ t ≤ T := by omega
    simp only [response, a1, ite_false]

/-- **Uniqueness**: any solution after news at `T` is the closed form. -/
theorem isSol_news_iff (M σ r : ℝ) (T : ℕ) (c : ℕ → ℝ) :
    IsSol M σ (news T r) c ↔ c = response M σ r T := by
  constructor
  · rintro ⟨hc, N, hN⟩
    -- after `T` the path is zero
    have hz : ∀ k t, T < t → N ≤ t + k → c t = 0 := by
      intro k
      induction k with
      | zero => intro t _ h; exact hN t h
      | succ k ih =>
        intro t hT h
        have h1 := ih (t + 1) (by omega) (by omega)
        have hne : t ≠ T := by omega
        rw [hc t, h1]; simp [news, hne]
    have hz' : ∀ t, T < t → c t = 0 := fun t ht => hz N t ht (by omega)
    -- up to `T`, backward induction
    have hb : ∀ d t, t + d = T → c t = -σ * r * M ^ d := by
      intro d
      induction d with
      | zero => intro t ht; simp at ht; subst ht; rw [hc, hz' _ (by omega)]; simp [news]
      | succ d ih =>
        intro t ht
        rw [hc t, ih (t + 1) (by omega), pow_succ]
        have hne : t ≠ T := by omega
        simp [news, hne]; ring
    funext t
    simp only [response]
    split_ifs with h
    · exact hb (T - t) t (by omega)
    · exact hz' t (by omega)
  · rintro rfl; exact response_isSol M σ r T

/-- **Impact effect** `c_0 = −σ r M^T`. -/
theorem impact {M σ r : ℝ} {T : ℕ} {c : ℕ → ℝ} (h : IsSol M σ (news T r) c) :
    c 0 = -σ * r * M ^ T := by
  rw [(isSol_news_iff M σ r T c).1 h]; simp [response]

/-- **The forward-guidance puzzle**: with the standard Euler equation the
impact effect does not depend on the horizon. -/
theorem puzzle {σ r : ℝ} {T : ℕ} {c : ℕ → ℝ} (h : IsSol 1 σ (news T r) c) : c 0 = -σ * r := by
  rw [impact h]; simp

/-- **Cumulative puzzle**: the cumulative response grows linearly in `T`. -/
theorem cumulative_puzzle {σ r : ℝ} {T : ℕ} {c : ℕ → ℝ} (h : IsSol 1 σ (news T r) c) :
    ∑ t ∈ Finset.range (T + 1), c t = -σ * r * (T + 1) := by
  rw [(isSol_news_iff 1 σ r T c).1 h]
  rw [Finset.sum_congr rfl (g := fun _ => -σ * r) (fun t ht => by
    simp only [response, one_pow, mul_one]
    have : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
    simp [this])]
  simp; ring

/-- **Horizon discounting**: with `0 < |M| < 1` and `σ r ≠ 0`, the impact
effect strictly shrinks in absolute value with the horizon. -/
theorem impact_strictAnti {M σ r : ℝ} (hM0 : M ≠ 0) (hM1 : |M| < 1) (hσr : σ * r ≠ 0)
    {T T' : ℕ} (hT : T < T') {c c' : ℕ → ℝ} (h : IsSol M σ (news T r) c)
    (h' : IsSol M σ (news T' r) c') : |c' 0| < |c 0| := by
  rw [impact h, impact h']
  simp only [abs_mul, abs_neg, abs_pow]
  have : 0 < |σ| * |r| := by rw [← abs_mul]; exact abs_pos.2 hσr
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (abs_pos.2 hM0) hM1 hT) this

/-- **Compounding aggravates the puzzle**: with `M > 1` the impact effect
strictly grows in absolute value with the horizon. -/
theorem impact_strictMono {M σ r : ℝ} (hM1 : 1 < M) (hσr : σ * r ≠ 0)
    {T T' : ℕ} (hT : T < T') {c c' : ℕ → ℝ} (h : IsSol M σ (news T r) c)
    (h' : IsSol M σ (news T' r) c') : |c 0| < |c' 0| := by
  have hM0 : 0 < M := by linarith
  rw [impact h, impact h']
  simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hM0]
  have : 0 < |σ| * |r| := by rw [← abs_mul]; exact abs_pos.2 hσr
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hM1 hT) this

/-- **Far-future promises vanish**: with `|M| < 1` the impact effect of
news at horizon `T` tends to zero as `T → ∞`. -/
theorem impact_tendsto_zero {M σ r : ℝ} (hM : |M| < 1) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol M σ (news T r) (c T)) :
    Filter.Tendsto (fun T => c T 0) Filter.atTop (nhds 0) := by
  simp_rw [fun T => impact (hc T)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hM).const_mul (-σ * r)

/-- **The cumulative puzzle is unbounded.** -/
theorem cumulative_unbounded {σ r : ℝ} (hσr : σ * r ≠ 0) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol 1 σ (news T r) (c T)) :
    Filter.Tendsto (fun T => |∑ t ∈ Finset.range (T + 1), c T t|) Filter.atTop Filter.atTop := by
  simp_rw [fun T => cumulative_puzzle (hc T), abs_mul]
  have hp : 0 < |-σ| * |r| := by rw [← abs_mul]; exact abs_pos.2 (by simpa using hσr)
  refine Filter.Tendsto.const_mul_atTop hp ?_
  have : Filter.Tendsto (fun T : ℕ => ((T : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards with T
  rw [abs_of_pos (by positivity)]

/-- **Discounting bounds the cumulative response.** -/
theorem cumulative_discounted {M σ r : ℝ} (hM : M ≠ 1) {T : ℕ} {c : ℕ → ℝ}
    (h : IsSol M σ (news T r) c) :
    ∑ t ∈ Finset.range (T + 1), c t = -σ * r * ((M ^ (T + 1) - 1) / (M - 1)) := by
  rw [(isSol_news_iff M σ r T c).1 h]
  have e : ∀ t ∈ Finset.range (T + 1), response M σ r T t = -σ * r * M ^ (T - t) := by
    intro t ht
    have : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
    simp [response, this]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← geom_sum_eq hM]
  congr 1
  have := Finset.sum_range_reflect (fun j => M ^ j) (T + 1)
  simpa using this

theorem cumulative_tendsto {M σ r : ℝ} (hM : |M| < 1) {c : ℕ → ℕ → ℝ}
    (hc : ∀ T, IsSol M σ (news T r) (c T)) :
    Filter.Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), c T t) Filter.atTop
      (nhds (-σ * r / (1 - M))) := by
  have hM1 : M ≠ 1 := by intro h; rw [h] at hM; simp at hM
  have hM1' : M - 1 ≠ 0 := sub_ne_zero.2 hM1
  simp_rw [fun T => cumulative_discounted hM1 (hc T)]
  have hp : Filter.Tendsto (fun T : ℕ => M ^ (T + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hM).comp (Filter.tendsto_add_atTop_nat 1)
  have := ((hp.sub_const 1).div_const (M - 1)).const_mul (-σ * r)
  convert this using 2
  have : (1 : ℝ) - M ≠ 0 := by intro h; exact hM1' (by linarith)
  field_simp
  ring

/-- Solutions under the convergence selection. -/
def IsSolConv (M σ : ℝ) (r c : ℕ → ℝ) : Prop :=
  (∀ t, c t = M * c (t + 1) - σ * r t) ∧ Filter.Tendsto c Filter.atTop (nhds 0)

theorem response_tendsto (M σ r : ℝ) (T : ℕ) :
    Filter.Tendsto (response M σ r T) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop T] with t ht
  have : ¬ t ≤ T := by omega
  simp [response, this]

/-- **With `|M| ≤ 1`, convergence selects the same unique equilibrium.** -/
theorem isSolConv_news_iff {M : ℝ} (hM : |M| ≤ 1) (σ r : ℝ) (T : ℕ) (c : ℕ → ℝ) :
    IsSolConv M σ (news T r) c ↔ c = response M σ r T := by
  constructor
  · rintro ⟨hc, hlim⟩
    have hr := (response_isSol M σ r T).1
    set d := fun t => c t - response M σ r T t with hd
    have hrec : ∀ t, d t = M * d (t + 1) := fun t => by
      simp only [hd]; rw [hc t, hr t]; ring
    have hpow : ∀ s n, d s = M ^ n * d (n + s) := by
      intro s n
      induction n with
      | zero => simp
      | succ n ih => rw [ih, hrec, pow_succ, show n + s + 1 = n + 1 + s by ring]; ring
    have hdlim : Filter.Tendsto d Filter.atTop (nhds 0) := by
      simpa using hlim.sub (response_tendsto M σ r T)
    have hz : ∀ s, d s = 0 := by
      intro s
      have hl : Filter.Tendsto (fun n => |d (n + s)|) Filter.atTop (nhds 0) := by
        simpa using ((Filter.tendsto_add_atTop_iff_nat s).2 hdlim).abs
      have hb : ∀ n, |d s| ≤ |d (n + s)| := fun n => by
        rw [hpow s n, abs_mul, abs_pow]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hM)
      exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' hl hb) (abs_nonneg _))
    funext t
    have := hz t
    simp only [hd] at this
    linarith
  · rintro rfl; exact ⟨(response_isSol M σ r T).1, response_tendsto M σ r T⟩

/-- **Indeterminacy under compounding**: with `M > 1`, adding any multiple
of `M^{−t}` gives another convergent solution, different when `k ≠ 0`. -/
theorem indeterminate {M : ℝ} (hM : 1 < M) (σ r : ℝ) (T : ℕ) (k : ℝ) :
    IsSolConv M σ (news T r) (fun t => response M σ r T t + k * M⁻¹ ^ t) ∧
      (k ≠ 0 → (fun t => response M σ r T t + k * M⁻¹ ^ t) ≠ response M σ r T) := by
  have hM0 : M ≠ 0 := by linarith
  have hr := (response_isSol M σ r T).1
  refine ⟨⟨fun t => ?_, ?_⟩, fun hk h => ?_⟩
  · simp only; rw [hr t, pow_succ]; field_simp; ring
  · have h1 : Filter.Tendsto (fun t : ℕ => M⁻¹ ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
        (inv_lt_one_of_one_lt₀ hM)
    simpa using (response_tendsto M σ r T).add (h1.const_mul k)
  · have := congrFun h 0
    simp at this
    exact hk this

end ForwardGuidance
end Econ

end
