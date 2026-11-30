/-
# Kiyotaki–Moore: persistence derived from net worth

Kiyotaki and Moore (1997), "Credit Cycles", JPE, §2 (eqs. for farmers'
landholding and the linearized dynamics `k̂_t = (η/(1+η)) k̂_{t−1}`);
Brunnermeier–Eisenbach–Sannikov (2013), "Macroeconomics with Financial
Frictions: A Survey", §2.

**Setting.** Farmers hold land `k_t`, produce `a k_{t−1}` of tradable output
from last period's land, and borrow against next period's land value: the
collateral constraint binds, `R b_t = q_{t+1} k_t` (`Binding`). Each period
they repay debt and spend all net worth on land:
`q_t k_t − b_t = (a + q_t) k_{t−1} − R b_{t−1}` (`Budget`); with the
constraint binding this is `(q_t − q_{t+1}/R) k_t = (a + q_t) k_{t−1} − R b_{t−1}`, where
`u_t = q_t − q_{t+1}/R` is the user cost (the down payment per unit of
land). The land market clears when the user cost equals the gatherers'
marginal valuation, here isoelastic in farmers' holdings,
`u(k) = a (k/k*)^{1/η}` (`userCost`, `η > 0` the elasticity of farmers' land
residual land supply to farmers with respect to the user cost at the
steady state `k*`).

**Results.**
* `holdings_law`: combining binding constraints and budgets,
  `u_t k_t = a k_{t−1}`: only last period's output finances the down
  payment.
* `steady_path`: `k ≡ k*`, `q ≡ Ra/(R − 1)` is a steady state;
  `exists_path`: from any initial holdings `k₀ > 0` there is a path
  satisfying all three conditions (so the laws below are not vacuous off
  the steady state).
* `log_law`, `log_path`: with land-market clearing, log deviations
  `x_t = log(k_t/k*)` follow **exactly** `x_{t+1} = λ x_t` with
  `λ = η/(1 + η) ∈ (0, 1)`: persistence is derived from the slow rebuilding
  of net worth, not assumed.
* `lam_strictMono`: more elastic residual land supply, more persistence.
* `tendsto_kstar`: holdings converge back to `k*`.
* `holdingsEq_bridge`: the derived path satisfies the exogenous law of
  motion `Econ.DynamicKM.Params.HoldingsEq` of the stylized dynamic model
  whenever its persistence parameter is `η/(1 + η)`, with deviations measured
  in logs (exact here; DynamicKM's level deviations agree to first order).

**Deviations.** Only farmers' side and a reduced-form isoelastic user-cost
schedule (KM derive it from gatherers' technology; isoelasticity makes the
log-linear law exact rather than first-order); no farmer consumption of
non-tradable output; only the propagation half of KM §2: the constraint binds at every date,
so the unanticipated date-0 revaluation and the impact multiplier are not
formalized here (see `DynamicKM`); price positivity and the no-bubble
condition are not imposed in `exists_path` (its price is defined by
forward recursion of the clearing condition).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import EconLean.Macro.Credit.DynamicKM
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace KMPersistence

open Real

/-- Primitives. -/
structure Params where
  a : ℝ
  R : ℝ
  kstar : ℝ
  η : ℝ
  ha : 0 < a
  hR : 1 < R
  hk : 0 < kstar
  hη : 0 < η

namespace Params

variable (P : Params)

/-- The binding collateral constraint at every date. -/
def Binding (k q b : ℕ → ℝ) : Prop := ∀ t, P.R * b t = q (t + 1) * k t

/-- Farmers' budgets for `t ≥ 1`: land purchases net of new borrowing equal
output plus the value of old land net of debt repayment. -/
def Budget (k q b : ℕ → ℝ) : Prop :=
  ∀ t, q (t + 1) * k (t + 1) - b (t + 1) = (P.a + q (t + 1)) * k t - P.R * b t

/-- The land-market user cost as a function of farmers' holdings. -/
def userCost (k : ℝ) : ℝ := P.a * (k / P.kstar) ^ (1 / P.η)

/-- Land-market clearing at every date `t ≥ 1`. -/
def Clearing (k q : ℕ → ℝ) : Prop := ∀ t, q (t + 1) - q (t + 2) / P.R = P.userCost (k (t + 1))

/-- **Only output finances the down payment.** -/
theorem holdings_law {k q b : ℕ → ℝ} (hB : P.Binding k q b) (hBud : P.Budget k q b) (t : ℕ) :
    (q (t + 1) - q (t + 2) / P.R) * k (t + 1) = P.a * k t := by
  have h1 := hB (t + 1)
  have h0 := hB t
  have hBt := hBud t
  have hR := (zero_lt_one.trans P.hR).ne'
  have : b (t + 1) = q (t + 1 + 1) * k (t + 1) / P.R := by rw [← h1]; field_simp
  rw [this] at hBt
  rw [sub_mul, div_mul_eq_mul_div]
  linear_combination hBt - h0

/-- The user cost at the steady state equals output per unit of land. -/
theorem steady_state : P.userCost P.kstar = P.a := by
  simp [userCost, div_self P.hk.ne']

/-- The persistence parameter `η/(1 + η)`. -/
def lam : ℝ := P.η / (1 + P.η)

theorem lam_mem : 0 < P.lam ∧ P.lam < 1 := by
  have := P.hη
  constructor
  · exact div_pos this (by linarith)
  · rw [lam, div_lt_one (by linarith)]; linarith

/-- **Persistence is derived**: log deviations follow `x_{t+1} = λ x_t`. -/
theorem log_law {k q b : ℕ → ℝ} (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b)
    (hBud : P.Budget k q b) (hC : P.Clearing k q) (t : ℕ) :
    log (k (t + 1) / P.kstar) = P.lam * log (k t / P.kstar) := by
  have h := P.holdings_law hB hBud t
  rw [hC t, userCost] at h
  set y := k (t + 1) / P.kstar
  have hy : 0 < y := div_pos (hpos _) P.hk
  have hx : 0 < k t / P.kstar := div_pos (hpos _) P.hk
  -- `y^{1/η} · y = k_t/k*`
  have hk1 : k (t + 1) = y * P.kstar := by simp only [y]; field_simp [P.hk.ne']
  have h2 : y ^ (1 / P.η) * y * P.kstar = k t := by
    apply mul_left_cancel₀ P.ha.ne'
    rw [← h, hk1]; ring
  have e : y ^ (1 / P.η) * y = k t / P.kstar := by
    rw [eq_div_iff P.hk.ne']; exact h2
  have hl := congrArg log e
  rw [log_mul (rpow_pos_of_pos hy _).ne' hy.ne', log_rpow hy] at hl
  have hη := P.hη
  simp only [lam]
  field_simp
  field_simp at hl
  linarith

/-- The whole path: `x_t = λ^t x_0`. -/
theorem log_path {k q b : ℕ → ℝ} (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b)
    (hBud : P.Budget k q b) (hC : P.Clearing k q) (t : ℕ) :
    log (k t / P.kstar) = P.lam ^ t * log (k 0 / P.kstar) := by
  induction t with
  | zero => simp
  | succ t ih => rw [P.log_law hpos hB hBud hC t, ih, pow_succ]; ring

/-- **More elastic residual land supply, more persistence.** -/
theorem lam_strictMono (P' : Params) (h : P.η < P'.η) : P.lam < P'.lam := by
  have := P.hη
  simp only [lam]
  rw [div_lt_div_iff₀ (by linarith) (by linarith [P'.hη])]
  linarith

/-- **Bridge to the stylized dynamic model**: the derived log deviations
satisfy `DynamicKM`'s law of motion with persistence `η/(1 + η)`. -/
theorem holdingsEq_bridge {k q b : ℕ → ℝ} (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b)
    (hBud : P.Budget k q b) (hC : P.Clearing k q) (D : DynamicKM.Params) (hD : D.lam = P.lam) :
    D.HoldingsEq fun t => log (k t / P.kstar) := fun t => by
  rw [hD]; exact P.log_law hpos hB hBud hC t

/-- **Non-vacuity**: the steady state `k ≡ k*`, `q ≡ R a/(R − 1)`,
`b ≡ q k*/R` satisfies all three conditions. -/
theorem steady_path :
    let q : ℕ → ℝ := fun _ => P.R * P.a / (P.R - 1)
    P.Binding (fun _ => P.kstar) q (fun _ => q 0 * P.kstar / P.R) ∧
      P.Budget (fun _ => P.kstar) q (fun _ => q 0 * P.kstar / P.R) ∧
      P.Clearing (fun _ => P.kstar) q := by
  have hR : P.R - 1 ≠ 0 := by linarith [P.hR]
  have hR0 : P.R ≠ 0 := by linarith [P.hR]
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only; field_simp
  · simp only; field_simp; ring
  · simp only; rw [P.steady_state]; field_simp

/-- **Holdings converge back to the steady state.** -/
theorem tendsto_kstar {k q b : ℕ → ℝ} (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b)
    (hBud : P.Budget k q b) (hC : P.Clearing k q) :
    Filter.Tendsto k Filter.atTop (nhds P.kstar) := by
  obtain ⟨h0, h1⟩ := P.lam_mem
  have hl : Filter.Tendsto (fun t => log (k t / P.kstar)) Filter.atTop (nhds 0) := by
    have e : (fun t => log (k t / P.kstar)) = fun t => P.lam ^ t * log (k 0 / P.kstar) :=
      funext (P.log_path hpos hB hBud hC)
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const
      (log (k 0 / P.kstar))
  have he : ∀ t, k t = P.kstar * exp (log (k t / P.kstar)) := fun t => by
    rw [exp_log (div_pos (hpos t) P.hk)]; field_simp [P.hk.ne']
  have := ((continuous_exp.tendsto 0).comp hl).const_mul P.kstar
  rw [exp_zero, mul_one] at this
  exact this.congr fun t => (he t).symm

/-- The candidate path from `k₀`: `log(k_t/k*) = λ^t log(k₀/k*)`. -/
def kPath (k0 : ℝ) (t : ℕ) : ℝ := P.kstar * exp (P.lam ^ t * log (k0 / P.kstar))

/-- Prices from forward recursion of the clearing condition. -/
def qPath (k0 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => P.R * (qPath k0 (n + 1) - P.userCost (P.kPath k0 (n + 1)))

theorem userCost_kPath (k0 : ℝ) (t : ℕ) :
    P.userCost (P.kPath k0 (t + 1)) * P.kPath k0 (t + 1) = P.a * P.kPath k0 t := by
  have hk := P.hk.ne'
  have hη := P.hη.ne'
  have h1η : (1 + P.η) ≠ 0 := by linarith [P.hη]
  set c := log (k0 / P.kstar)
  simp only [userCost, kPath]
  rw [mul_div_cancel_left₀ _ hk, ← exp_mul]
  have e : exp (P.lam ^ (t + 1) * c * (1 / P.η)) * exp (P.lam ^ (t + 1) * c) =
      exp (P.lam ^ t * c) := by
    rw [← exp_add]; congr 1; simp only [lam, pow_succ]; field_simp
  linear_combination (P.a * P.kstar) * e

/-- **Non-vacuity off the steady state.** -/
theorem exists_path (k0 : ℝ) (hk0 : 0 < k0) :
    ∃ k q b : ℕ → ℝ, k 0 = k0 ∧ (∀ t, 0 < k t) ∧ P.Binding k q b ∧ P.Budget k q b ∧
      P.Clearing k q := by
  have hR : P.R ≠ 0 := by linarith [P.hR]
  refine ⟨P.kPath k0, P.qPath k0, fun t => P.qPath k0 (t + 1) * P.kPath k0 t / P.R,
    ?_, fun t => mul_pos P.hk (exp_pos _), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [kPath, pow_zero, one_mul]; rw [exp_log (div_pos hk0 P.hk)]; field_simp [P.hk.ne']
  · field_simp
  · have hc : P.qPath k0 (t + 2) = P.R * (P.qPath k0 (t + 1) - P.userCost (P.kPath k0 (t + 1))) :=
      rfl
    have := P.userCost_kPath k0 t
    simp only
    rw [show t + 1 + 1 = t + 2 from rfl, hc]
    field_simp
    linear_combination this
  · show P.qPath k0 (t + 1) - P.qPath k0 (t + 2) / P.R = _
    rw [show P.qPath k0 (t + 2) = P.R * (P.qPath k0 (t + 1) - P.userCost (P.kPath k0 (t + 1)))
      from rfl]
    field_simp; ring

end Params
end KMPersistence
end Econ

end
