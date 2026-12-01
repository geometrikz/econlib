/-
# Summability of AR ψ-weights from the root condition

Hamilton, *Time Series Analysis* (1994), §1.2 (the companion form and `ψⱼ = (Fʲ)₁₁`) and §3.4;
Brockwell and Davis (1991), Thm 3.1.1 (existence direction only, see Scope).

For a pure AR(p+1), `φ(L) x_t = ε_t` (MA part `θ = δ₀`), the ψ-weights are the top-left entries
of the powers of the companion matrix: `ψⱼ = (Cʲ e₀)₀` (`psiW_ar_eq_companion`). Hence
`|ψⱼ| ≤ ‖Cʲ‖`, and when the companion VAR is stable, which by `stable_iff_roots_outside` holds
iff every root of `φ(z)` lies outside the unit circle, the ψ-weights are absolutely summable
(`summable_psiW_ar`, `summable_psiW_ar_of_roots`). Combined with `psi_ma_isARMA`, the MA(∞)
series `Σ ψⱼ ε_{t−j}` then solves the AR recursion for every bounded `ε`
(`ar_ma_isARMA_of_roots`).

* `psiW_arma11_summable` : the ARMA(1, 1) weights `ψ₀ = 1`, `ψ_{j+1} = aʲ(a + b)` are absolutely
  summable when `|a| < 1` (proved from the closed form, not from a general ARMA theorem).

Scope: the companion argument covers pure AR; for a general finite MA part the weights are a
finite combination of shifted AR weights (not formalized here). The representation is existence
only, pathwise for bounded `ε` (as in `ARMA.lean`, this excludes Gaussian noise); the L² theory,
uniqueness among stationary solutions, and the converse (summable `ψ` ⇒ root condition) of
Brockwell–Davis Thm 3.1.1 are not stated here.
-/
module

public import EconLean.Econometrics.TimeSeries.PsiWeights

@[expose] public section

namespace Econ.TimeSeries.ARMA

open Finset Matrix

variable {p : ℕ}

/-- The MA part of a pure AR: `θ = δ₀`. -/
def delta0 : ℕ → ℝ := fun j => if j = 0 then 1 else 0

/-- The companion iterates `sⱼ = Cʲ e₀`. -/
noncomputable def compIter (φ : Fin (p + 1) → ℝ) (j : ℕ) : Fin (p + 1) → ℝ :=
  (compCLM φ ^ j) (e0 1)

lemma compIter_succ (φ : Fin (p + 1) → ℝ) (j : ℕ) :
    compIter φ (j + 1) = companion φ *ᵥ compIter φ j := by
  simp only [compIter]
  rw [pow_succ']
  rfl

/-- The coordinates of `Cʲ e₀` are lagged copies of its first coordinate. -/
lemma compIter_apply (φ : Fin (p + 1) → ℝ) (j : ℕ) (i : Fin (p + 1)) :
    compIter φ j i = if (i : ℕ) ≤ j then compIter φ (j - i) 0 else 0 := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.le_zero, Fin.val_eq_zero_iff, Nat.zero_sub]
    split_ifs with h
    · rw [h]
    · simp [compIter, e0, h]
  | succ j ih =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · rw [compIter_succ, companion_mulVec_succ, ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h : (i' : ℕ) ≤ j
      · have h1 : (i' : ℕ) + 1 ≤ j + 1 := by omega
        have e : j + 1 - ((i' : ℕ) + 1) = j - i' := by omega
        simp only [h, h1, e, ↓reduceIte]
      · have h1 : ¬ ((i' : ℕ) + 1 ≤ j + 1) := by omega
        simp only [h, h1, ↓reduceIte]

/-- **AR ψ-weights from the companion matrix**: `ψⱼ = (Cʲ e₀)₀`. -/
theorem psiW_ar_eq_companion (φ : Fin (p + 1) → ℝ) (j : ℕ) :
    psiW φ delta0 j = compIter φ j 0 := by
  have h := psiW_unique φ delta0 (ψ := fun j => compIter φ j 0) ?_
  · exact (congrFun h j).symm
  intro j
  cases j with
  | zero => simp [delta0, compIter, e0]
  | succ j =>
    simp only [delta0, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
    rw [compIter_succ, companion_mulVec_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [compIter_apply]
    by_cases hk : (k : ℕ) ≤ j
    · have h1 : (k : ℕ) + 1 ≤ j + 1 := by omega
      have e : j + 1 - ((k : ℕ) + 1) = j - k := by omega
      simp only [hk, h1, e, ↓reduceIte]
    · have h1 : ¬ ((k : ℕ) + 1 ≤ j + 1) := by omega
      simp only [hk, h1, ↓reduceIte, mul_zero]

/-- `|ψⱼ| ≤ ‖Cʲ‖`. -/
lemma abs_psiW_ar_le (φ : Fin (p + 1) → ℝ) (j : ℕ) :
    |psiW φ delta0 j| ≤ ‖compCLM φ ^ j‖ := by
  rw [psiW_ar_eq_companion]
  calc |compIter φ j 0| = ‖compIter φ j 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖compIter φ j‖ := norm_le_pi_norm _ 0
    _ ≤ ‖compCLM φ ^ j‖ * ‖(e0 1 : Fin (p + 1) → ℝ)‖ := (compCLM φ ^ j).le_opNorm _
    _ = ‖compCLM φ ^ j‖ := by rw [norm_e0, abs_one, mul_one]

/-- **Stability implies absolutely summable ψ-weights.** -/
theorem summable_psiW_ar {φ : Fin (p + 1) → ℝ} (hφ : VAR.Stable (compCLM φ)) :
    Summable fun j => |psiW φ delta0 j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_psiW_ar_le φ) hφ

/-- **The root condition implies absolutely summable ψ-weights**: if every root of
`φ(z) = 1 − Σⱼ φⱼ z^{j+1}` lies outside the unit circle, `Σ |ψⱼ| < ∞`. -/
theorem summable_psiW_ar_of_roots {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖) :
    Summable fun j => |psiW φ delta0 j| :=
  summable_psiW_ar ((stable_iff_roots_outside φ).2 hroots)

/-- **Causal AR(p+1) representation (existence, bounded `ε`).** Under the root condition, for every bounded `ε`,
`x_t = Σⱼ ψⱼ ε_{t−j}` solves `x_t = Σₖ φₖ x_{t−1−k} + ε_t`. -/
theorem ar_ma_isARMA_of_roots {φ : Fin (p + 1) → ℝ}
    (hroots : ∀ z : ℂ, lagPoly (fun j => (φ j : ℂ)) z = 0 → 1 < ‖z‖)
    {ε : ℤ → ℝ} {K : ℝ} (hε : ∀ t, |ε t| ≤ K) :
    IsARMA 0 φ ε (fun t => ∑' j : ℕ, psiW φ delta0 j * ε (t - j)) := by
  have h := psi_ma_isARMA φ delta0 (summable_psiW_ar_of_roots hroots) hε
  have hw : (fun t => ∑' j : ℕ, delta0 j * ε (t - j)) = ε := by
    funext t
    rw [tsum_eq_single 0 fun j hj => by simp [delta0, hj]]
    simp [delta0]
  rwa [hw] at h

/-- **ARMA(1, 1) witness with a nontrivial MA part**: for `|a| < 1` the weights of
`x_t = a x_{t−1} + ε_t + b ε_{t−1}` are absolutely summable. -/
theorem psiW_arma11_summable {a : ℝ} (ha : |a| < 1) (b : ℝ) :
    Summable fun j =>
      |psiW (p := 0) (fun _ => a) (fun j => if j = 0 then 1 else if j = 1 then b else 0) j| := by
  refine (summable_nat_add_iff 1).mp ?_
  simp_rw [(psiW_arma11 a b).2, abs_mul, abs_pow]
  exact (summable_geometric_of_lt_one (abs_nonneg _) ha).mul_right _

/-- **Non-vacuity.** The AR(1) with `φ = 1/2` satisfies the root condition (its only root is
`z = 2`), so its ψ-weights are summable by `summable_psiW_ar_of_roots`. -/
theorem psi_summable_witness :
    (∀ z : ℂ, lagPoly (p := 0) (fun _ => ((1 / 2 : ℝ) : ℂ)) z = 0 → 1 < ‖z‖) ∧
    Summable fun j => |psiW (p := 0) (fun _ => (1 / 2 : ℝ)) delta0 j| := by
  have hroots : ∀ z : ℂ, lagPoly (p := 0) (fun _ => ((1 / 2 : ℝ) : ℂ)) z = 0 → 1 < ‖z‖ := by
    intro z hz
    have : z = 2 := by
      have : (1 : ℂ) - (1 / 2) * z = 0 := by simpa [lagPoly] using hz
      linear_combination -2 * this
    subst this; norm_num
  exact ⟨hroots, summable_psiW_ar_of_roots hroots⟩

end Econ.TimeSeries.ARMA
