/-
# Restricted least squares and the SSR form of the F statistic

Hayashi, *Econometrics* (2000), §1.4 (the F-test as a comparison of restricted and unrestricted SSR);
Greene, *Econometric Analysis*, §5.3–5.4; Amemiya (1985) §1.4.

Pure least-squares algebra for any outcome vector `y`, design `X` with `XᵀX` invertible and
`q` linear restrictions `Rb = c` with `K = R(XᵀX)⁻¹Rᵀ` invertible:

* `restrictedCoef` : the restricted least-squares estimator
  `β̃ = β̂ − (XᵀX)⁻¹Rᵀ K⁻¹ (Rβ̂ − c)`; it satisfies the restrictions (`mulVec_restrictedCoef`).
* `sse_eq_ssr_add` : for every `b`, `‖y − Xb‖² = SSR + (b − β̂)ᵀXᵀX(b − β̂)` (Pythagoras).
* `sse_restrictedCoef_le` : `β̃` minimises `‖y − Xb‖²` over `{b : Rb = c}`.
* `sse_restrictedCoef_sub` : `SSR_R − SSR_U = (Rβ̂ − c)ᵀ K⁻¹ (Rβ̂ − c)`.
* `fStatNL_eq_ssr` : hence `F = ((SSR_R − SSR_U)/q) / (SSR_U/(n − k))`, the textbook
  "restricted versus unrestricted residual sum of squares" form, which with `NormalLinear`
  has the `F(q, n − k)` distribution under `H₀` (`map_fStat_ssr`).
* `restricted_witness` : the intercept-only model with `n = 3`, testing `β = 0` (the restriction
  set is a point); `restricted_slope_witness` : intercept and slope, testing slope `= 0` (the
  restriction set is a line).
-/
module

public import EconLean.Econometrics.NormalLinear

@[expose] public section

namespace Econ.NormalLinear

open Matrix

variable {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin q) (Fin k) ℝ)
  (c : Fin q → ℝ) (y : Fin n → ℝ)

/-- The sum of squared errors `‖y − Xb‖²` at a candidate coefficient `b`. -/
noncomputable def sse (b : Fin k → ℝ) : ℝ := (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

/-- The **restricted least-squares estimator** `β̃ = β̂ − (XᵀX)⁻¹Rᵀ(R(XᵀX)⁻¹Rᵀ)⁻¹(Rβ̂ − c)`. -/
noncomputable def restrictedCoef : Fin k → ℝ :=
  olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c)))

variable {X R c y}

lemma dot_mulVec_symm {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : Sᵀ = S) (u v : Fin m → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

lemma mulVec_dot_eq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (u : Fin b → ℝ) (v : Fin a → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- The normal equations: `Xᵀ(y − Xβ̂) = 0`. -/
lemma olsCoef_normal_equations (hX : IsUnit (Xᵀ * X).det) : Xᵀ *ᵥ resid X y = 0 := by
  rw [resid, olsCoef, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hX, one_mulVec,
    sub_self]

/-- **The restricted estimator satisfies the restrictions**: `Rβ̃ = c`. -/
theorem mulVec_restrictedCoef (hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det) :
    R *ᵥ restrictedCoef X R c y = c := by
  rw [restrictedCoef, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hK, one_mulVec, sub_sub_cancel]

/-- **Pythagoras for least squares**: `‖y − Xb‖² = SSR + (b − β̂)ᵀXᵀX(b − β̂)`. -/
theorem sse_eq_ssr_add (hX : IsUnit (Xᵀ * X).det) (b : Fin k → ℝ) :
    sse X y b = ssr X y + (b - olsCoef X y) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - olsCoef X y)) := by
  set d := b - olsCoef X y with hd
  have hy : y - X *ᵥ b = resid X y - X *ᵥ d := by
    rw [hd, resid, mulVec_sub]; abel
  have hcross : (X *ᵥ d) ⬝ᵥ resid X y = 0 := by
    rw [mulVec_dot_eq, olsCoef_normal_equations hX, dotProduct_zero]
  have hquad : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = d ⬝ᵥ ((Xᵀ * X) *ᵥ d) := by
    rw [mulVec_dot_eq, mulVec_mulVec]
  rw [sse, hy, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, dotProduct_comm _ (X *ᵥ d),
    hcross, hquad, ssr]
  ring

lemma gram_quad_nonneg (d : Fin k → ℝ) : 0 ≤ d ⬝ᵥ ((Xᵀ * X) *ᵥ d) := by
  rw [← mulVec_mulVec, ← mulVec_dot_eq]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma restricted_gap (hX : IsUnit (Xᵀ * X).det) :
    (Xᵀ * X) *ᵥ (restrictedCoef X R c y - olsCoef X y)
      = -(Rᵀ *ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) := by
  rw [restrictedCoef, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hX,
    one_mulVec]

/-- **Restricted least squares minimises the SSR under the restrictions**: for every `b` with
`Rb = c`, `‖y − Xβ̃‖² ≤ ‖y − Xb‖²`. -/
theorem sse_restrictedCoef_le (hX : IsUnit (Xᵀ * X).det)
    (hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det) {b : Fin k → ℝ} (hb : R *ᵥ b = c) :
    sse X y (restrictedCoef X R c y) ≤ sse X y b := by
  set δ := restrictedCoef X R c y - olsCoef X y with hδ
  set d := b - restrictedCoef X R c y with hdd
  have hRd : R *ᵥ d = 0 := by rw [hdd, mulVec_sub, hb, mulVec_restrictedCoef hK, sub_self]
  have hsplit : b - olsCoef X y = d + δ := by rw [hdd, hδ]; abel
  have hcross : d ⬝ᵥ ((Xᵀ * X) *ᵥ δ) = 0 := by
    rw [hδ, restricted_gap hX, dotProduct_neg, ← mulVec_dot_eq, hRd, zero_dotProduct, neg_zero]
  have hG : (Xᵀ * X)ᵀ = Xᵀ * X := gram_transpose X
  rw [sse_eq_ssr_add hX, sse_eq_ssr_add hX b, hsplit, ← hδ, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, hcross, dot_mulVec_symm hG δ d, hcross]
  linarith [gram_quad_nonneg (X := X) d]

/-- **The SSR difference**: `SSR_R − SSR_U = (Rβ̂ − c)ᵀ (R(XᵀX)⁻¹Rᵀ)⁻¹ (Rβ̂ − c)`. -/
theorem sse_restrictedCoef_sub (hX : IsUnit (Xᵀ * X).det)
    (hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det) :
    sse X y (restrictedCoef X R c y) - ssr X y
      = (R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c)) := by
  have hKt : (R * (Xᵀ * X)⁻¹ * Rᵀ)ᵀ = R * (Xᵀ * X)⁻¹ * Rᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, gramInv_transpose, Matrix.mul_assoc]
  have key : ∀ u : Fin q → ℝ,
      ((Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ u)))
        ⬝ᵥ (Rᵀ *ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ u))
      = u ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ u) := by
    intro u
    rw [dotProduct_comm ((Xᵀ * X)⁻¹ *ᵥ _), mulVec_dot_eq Rᵀ, transpose_transpose, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec, dotProduct_comm]
  have hδ : restrictedCoef X R c y - olsCoef X y
      = -((Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c)))) := by
    rw [restrictedCoef, sub_sub_cancel_left]
  rw [sse_eq_ssr_add hX, add_sub_cancel_left, restricted_gap hX, hδ, neg_dotProduct,
    dotProduct_neg, neg_neg, key]

/-- **The F statistic in SSR form**: `F = ((SSR_R − SSR_U)/q) / (SSR_U/(n − k))`. -/
theorem fStatNL_eq_ssr (hX : IsUnit (Xᵀ * X).det) (hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det) :
    fStatNL X R c y
      = ((sse X y (restrictedCoef X R c y) - ssr X y) / q) / (ssr X y / ((n - k : ℕ) : ℝ)) := by
  rw [fStatNL, sse_restrictedCoef_sub hX hK]

/-- **The SSR-form F statistic is `F(q, n − k)` under `H₀`** in the normal linear model. -/
theorem map_fStat_ssr (β : Fin k → ℝ) (σ : ℝ) (hX : IsUnit (Xᵀ * X).det) (hσ : σ ≠ 0)
    (hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det) (hnull : R *ᵥ β = c) :
    (stdG n).map (fun ω =>
      ((sse X (yObs X β σ ω) (restrictedCoef X R c (yObs X β σ ω)) - ssr X (yObs X β σ ω)) / q)
        / (ssr X (yObs X β σ ω) / ((n - k : ℕ) : ℝ))) = fisherF q (n - k) := by
  rw [← map_fStatNL β σ hX hσ R c hK hnull]
  congr 1
  funext ω
  exact (fStatNL_eq_ssr hX hK).symm

/-- **Non-vacuity.** Intercept-only design with `n = 3` (`XᵀX = 3`), testing `β = 0`
(`R = 1`, `c = 0`, `K = 1/3`): the restricted estimator is `0`, it minimises the SSR over the
restriction set, and with `β = 0`, `σ = 1` the SSR-form F statistic is `F(1, 2)`. -/
theorem restricted_witness (y : Fin 3 → ℝ) :
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit (Xᵀ * X).det ∧ IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det ∧
      restrictedCoef X R 0 y = 0 ∧
      (∀ b, R *ᵥ b = 0 → sse X y (restrictedCoef X R 0 y) ≤ sse X y b) ∧
      (stdG 3).map (fun ω =>
        ((sse X (yObs X 0 1 ω) (restrictedCoef X R 0 (yObs X 0 1 ω)) - ssr X (yObs X 0 1 ω)) / 1)
          / (ssr X (yObs X 0 1 ω) / ((3 - 1 : ℕ) : ℝ))) = fisherF 1 2 := by
  intro X R
  have hG : Xᵀ * X = Matrix.of fun _ _ => 3 := by
    ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply]
  have hGinv : (Xᵀ * X)⁻¹ = Matrix.of fun _ _ => (3 : ℝ)⁻¹ := by
    rw [hG, Matrix.inv_def, adjugate_fin_one, det_fin_one, Ring.inverse_eq_inv]
    ext i j; fin_cases i; fin_cases j; simp
  have hX : IsUnit (Xᵀ * X).det := by
    rw [hG, det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det := by
    rw [hGinv, det_fin_one]; exact isUnit_iff_ne_zero.mpr (by simp [R])
  have h0 : restrictedCoef X R 0 y = 0 := by
    have h := mulVec_restrictedCoef (y := y) (c := 0) hK
    simpa [R] using h
  refine ⟨hX, hK, h0, fun b hb => sse_restrictedCoef_le hX hK hb, ?_⟩
  simpa using map_fStat_ssr (X := X) (R := R) (c := 0) 0 1 hX one_ne_zero hK (mulVec_zero R)

/-- **Non-vacuity with a genuine constraint.** Intercept and slope, `n = 3`,
`X = [(1,0),(1,1),(1,2)]` (`det XᵀX = 6`), testing the slope `b₁ = 0` (`R = (0, 1)`, `q = 1`): the
restriction set is a line, `β̃` satisfies it and minimises the SSE over it, and with `β = 0`,
`σ = 1` the SSR-form F statistic is `F(1, 1)`. -/
theorem restricted_slope_witness (y : Fin 3 → ℝ) :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]
    let R : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    IsUnit (Xᵀ * X).det ∧ IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det ∧
      (restrictedCoef X R 0 y) 1 = 0 ∧
      (∀ b : Fin 2 → ℝ, b 1 = 0 → sse X y (restrictedCoef X R 0 y) ≤ sse X y b) ∧
      (stdG 3).map (fun ω =>
        ((sse X (yObs X 0 1 ω) (restrictedCoef X R 0 (yObs X 0 1 ω)) - ssr X (yObs X 0 1 ω)) / 1)
          / (ssr X (yObs X 0 1 ω) / ((3 - 2 : ℕ) : ℝ))) = fisherF 1 1 := by
  intro X R
  have hG : Xᵀ * X = !![3, 3; 3, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hdet : (Xᵀ * X).det = 6 := by rw [hG, det_fin_two_of]; norm_num
  have hX : IsUnit (Xᵀ * X).det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hK : IsUnit (R * (Xᵀ * X)⁻¹ * Rᵀ).det := by
    rw [Matrix.inv_def, hdet, hG, adjugate_fin_two_of, det_fin_one]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [R, Matrix.mul_apply, Fin.sum_univ_two, Ring.inverse_eq_inv]
  have hR : ∀ b : Fin 2 → ℝ, R *ᵥ b = (fun _ => b 1) := by
    intro b; funext i; fin_cases i; simp [R, mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (restrictedCoef X R 0 y) 1 = 0 := by
    have h := mulVec_restrictedCoef (y := y) (c := 0) hK
    rw [hR] at h
    exact congrFun h 0
  refine ⟨hX, hK, h1, fun b hb => sse_restrictedCoef_le hX hK ?_, ?_⟩
  · rw [hR]; funext i; simp [hb]
  · simpa using map_fStat_ssr (X := X) (R := R) (c := 0) 0 1 hX one_ne_zero hK (mulVec_zero R)

end Econ.NormalLinear
