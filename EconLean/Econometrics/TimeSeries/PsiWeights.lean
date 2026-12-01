/-
# ARMA ψ-weights: the MA(∞) coefficients `ψ(z) = θ(z)/φ(z)`

Hamilton, *Time Series Analysis* (1994), §3.4–3.5; Brockwell and Davis,
*Time Series: Theory and Methods* (1991), §3.3 (eq. 3.3.3).

For the ARMA model `φ(L) x_t = θ(L) ε_t` with lag polynomial `φ(z) = 1 − Σₖ φₖ z^{k+1}`
(`k < p + 1`) and MA coefficients `θ₀, θ₁, …` (for ARMA(p+1, q), `θⱼ = 0` for `j > q`; the usual
normalisation is `θ₀ = 1`; note `θⱼ` here is the coefficient of lag `j`, whereas the `ARMA.lean`
docstring writes `w_t = ε_t + Σ θₖ ε_{t−1−k}` with `θₖ` at lag `k + 1`), the ψ-weights are
computed by the recursion

  `ψⱼ = θⱼ + Σ_{k+1 ≤ j} φₖ ψ_{j−k−1}`.

* `psiW_eq`, `psiW_unique` : the recursion and the uniqueness of its solution.
* `psiW_powerSeries` : **`ψ(z) φ(z) = θ(z)`** as formal power series, i.e. `ψ = θ/φ`.
* `psiW_ar1`, `psiW_arma11` : closed forms `ψⱼ = aʲ` (AR(1)) and `ψ₀ = 1`,
  `ψ_{j+1} = aʲ(a + b)` (ARMA(1, 1)).
* `psi_ma_isARMA` : **if `Σ|ψⱼ| < ∞` and `ε` is bounded, then `x_t = Σⱼ ψⱼ ε_{t−j}` solves
  `x_t = Σₖ φₖ x_{t−1−k} + Σⱼ θⱼ ε_{t−j}`** (`IsARMA` with zero intercept).
* `psi_ar1_witness` : for `a = 1/2` the weights `(1/2)ʲ` are absolutely summable.

Scope: summability of `ψ` is assumed, not derived from the root condition of
`stable_iff_roots_outside`; the representation is pathwise for bounded `ε`, as in `ARMA.lean`.
-/
module

public import EconLean.Econometrics.TimeSeries.ARMA
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace Econ.TimeSeries.ARMA

open Finset

variable {p : ℕ}

/-- The ψ-weights of `φ(L) x = θ(L) ε`. -/
noncomputable def psiW (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | j => θ j + ∑ k : Fin (p + 1),
      if _h : (k : ℕ) + 1 ≤ j then φ k * psiW φ θ (j - ((k : ℕ) + 1)) else 0
  decreasing_by omega

/-- The ψ-recursion. -/
theorem psiW_eq (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ) (j : ℕ) :
    psiW φ θ j = θ j + ∑ k : Fin (p + 1),
      if (k : ℕ) + 1 ≤ j then φ k * psiW φ θ (j - ((k : ℕ) + 1)) else 0 := by
  rw [psiW]
  simp only [dite_eq_ite]

/-- **Uniqueness**: any solution of the ψ-recursion is `psiW`. -/
theorem psiW_unique (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ) {ψ : ℕ → ℝ}
    (h : ∀ j, ψ j = θ j + ∑ k : Fin (p + 1),
      if (k : ℕ) + 1 ≤ j then φ k * ψ (j - ((k : ℕ) + 1)) else 0) :
    ψ = psiW φ θ := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [h j, psiW_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [ih _ (by omega)]
    · rfl

/-- The lag polynomial `φ(z) = 1 − Σₖ φₖ z^{k+1}` as a formal power series. -/
noncomputable def lagPS (φ : Fin (p + 1) → ℝ) : PowerSeries ℝ :=
  1 - ∑ k : Fin (p + 1), PowerSeries.C (φ k) * PowerSeries.X ^ ((k : ℕ) + 1)

/-- **`ψ(z) φ(z) = θ(z)`**: the ψ-weights are the coefficients of `θ(z)/φ(z)`. -/
theorem psiW_powerSeries (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ) :
    PowerSeries.mk (psiW φ θ) * lagPS φ = PowerSeries.mk θ := by
  ext j
  rw [lagPS, mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, psiW_eq φ θ j]
  have hterm : ∀ k : Fin (p + 1), PowerSeries.coeff j
      (PowerSeries.mk (psiW φ θ) * (PowerSeries.C (φ k) * PowerSeries.X ^ ((k : ℕ) + 1)))
      = if (k : ℕ) + 1 ≤ j then φ k * psiW φ θ (j - ((k : ℕ) + 1)) else 0 := by
    intro k
    rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  ring

/-- **AR(1)**: `x_t = a x_{t−1} + ε_t` has `ψⱼ = aʲ`. -/
theorem psiW_ar1 (a : ℝ) (j : ℕ) :
    psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else 0) j = a ^ j := by
  induction j with
  | zero => rw [psiW_eq]; simp
  | succ j ih =>
    rw [psiW_eq]
    simp [ih, pow_succ, mul_comm]

/-- **ARMA(1, 1)**: `x_t = a x_{t−1} + ε_t + b ε_{t−1}` has `ψ₀ = 1`, `ψ_{j+1} = aʲ(a + b)`. -/
theorem psiW_arma11 (a b : ℝ) :
    psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else if j = 1 then b else 0) 0 = 1 ∧
    ∀ j : ℕ, psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else if j = 1 then b else 0)
      (j + 1) = a ^ j * (a + b) := by
  have h0 : psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else if j = 1 then b else 0) 0
      = 1 := by
    rw [psiW_eq]; simp
  refine ⟨h0, fun j => ?_⟩
  induction j with
  | zero => rw [psiW_eq]; simp [h0]; ring
  | succ j ih =>
    rw [psiW_eq]
    simp [ih]
    ring

/-- **The MA(∞) representation solves the ARMA recursion.** If the ψ-weights are absolutely
summable and `ε` is bounded, then `x_t = Σⱼ ψⱼ ε_{t−j}` satisfies
`x_t = Σₖ φₖ x_{t−1−k} + Σⱼ θⱼ ε_{t−j}`. -/
theorem psi_ma_isARMA (φ : Fin (p + 1) → ℝ) (θ : ℕ → ℝ)
    (hψ : Summable fun j => |psiW φ θ j|) {ε : ℤ → ℝ} {K : ℝ} (hε : ∀ t, |ε t| ≤ K) :
    IsARMA 0 φ (fun t => ∑' j : ℕ, θ j * ε (t - j))
      (fun t => ∑' j : ℕ, psiW φ θ j * ε (t - j)) := by
  intro t
  set ψ := psiW φ θ
  have hK : 0 ≤ K := (abs_nonneg _).trans (hε 0)
  have hsum : ∀ s : ℤ, Summable fun j : ℕ => ψ j * ε (s - j) := fun s =>
    Summable.of_norm_bounded (hψ.mul_right K) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hε _) (abs_nonneg _)
  -- the shifted series
  set g : Fin (p + 1) → ℕ → ℝ := fun k j =>
    if (k : ℕ) + 1 ≤ j then ψ (j - ((k : ℕ) + 1)) * ε (t - j) else 0
  have hgshift : ∀ k : Fin (p + 1), (fun j => g k (j + ((k : ℕ) + 1)))
      = fun j => ψ j * ε ((t - 1 - (k : ℤ)) - j) := by
    intro k; funext j
    simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    congr 2; push_cast; ring
  have hgsum : ∀ k, Summable (g k) := fun k =>
    (summable_nat_add_iff ((k : ℕ) + 1)).mp (by rw [hgshift k]; exact hsum _)
  have hgtsum : ∀ k, ∑' j, g k j = ∑' j, ψ j * ε ((t - 1 - (k : ℤ)) - j) := by
    intro k
    rw [← (hgsum k).sum_add_tsum_nat_add ((k : ℕ) + 1), hgshift k]
    have : ∑ j ∈ range ((k : ℕ) + 1), g k j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp only [g, ite_eq_right_iff]; intro h; simp at hj; omega
    rw [this, zero_add]
  -- pointwise: `θⱼ ε_{t−j} = ψⱼ ε_{t−j} − Σₖ φₖ gₖ(j)`
  have hpt : ∀ j, θ j * ε (t - j) = ψ j * ε (t - j) - ∑ k, φ k * g k j := by
    intro j
    have hj := psiW_eq φ θ j
    have : ∑ k : Fin (p + 1), φ k * g k j = (∑ k : Fin (p + 1),
        if (k : ℕ) + 1 ≤ j then φ k * ψ (j - ((k : ℕ) + 1)) else 0) * ε (t - j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g]; split_ifs <;> ring
    rw [this]
    change ψ j = _ at hj
    rw [hj]; ring
  have hw : ∑' j : ℕ, θ j * ε (t - j)
      = ∑' j, ψ j * ε (t - j) - ∑ k, φ k * ∑' j, ψ j * ε ((t - 1 - (k : ℤ)) - j) := by
    simp_rw [hpt]
    rw [Summable.tsum_sub (hsum t) (summable_sum fun k _ => (hgsum k).mul_left (φ k)),
      Summable.tsum_finsetSum fun k _ => (hgsum k).mul_left (φ k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left, hgtsum k]
  beta_reduce
  rw [hw]
  simp only [zero_add]
  have : ∀ k : Fin (p + 1), ∑' j : ℕ, ψ j * ε ((t - 1 - (k : ℤ)) - j)
      = ∑' j : ℕ, psiW φ θ j * ε (t - 1 - (k : ℤ) - j) := fun _ => rfl
  ring

/-- **Non-vacuity.** For the AR(1) with `a = 1/2` the ψ-weights `(1/2)ʲ` are absolutely summable,
so `psi_ma_isARMA` applies to every bounded `ε`. -/
theorem psi_ar1_witness :
    Summable (fun j => |psiW (p := 0) (fun _ => (1 / 2 : ℝ)) (fun j => if j = 0 then 1 else 0) j|) ∧
    ∀ j, psiW (p := 0) (fun _ => (1 / 2 : ℝ)) (fun j => if j = 0 then 1 else 0) j = (1 / 2) ^ j := by
  refine ⟨?_, psiW_ar1 _⟩
  simp_rw [psiW_ar1, abs_pow]
  exact summable_geometric_of_lt_one (abs_nonneg _) (by norm_num)

end Econ.TimeSeries.ARMA
