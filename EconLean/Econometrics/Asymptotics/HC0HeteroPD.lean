/-
# A heteroskedastic HC0 witness with a positive-definite sandwich

White (1980); Hayashi, *Econometrics* (2000), §2.5–2.6.

The witness `hc0_hetero_witness` has error variance `0` when `z = 0`, so its robust limit
`[[0, 0], [0, 2]]` is singular. Here the error is `ε = (1 + z)·η` on the same i.i.d. cells, so
(informally, from the cell table) `E[ε | z] = 0` and `Var(ε | z) = (1 + z)² ∈ {1, 4}`: every
observation is noisy and the noise grows with the regressor.

* `Q = E[xxᵀ] = [[1, ½], [½, ½]]`, `Ω = E[ε²xxᵀ] = [[5/2, 2], [2, 2]]`, `σ² = E[ε²] = 5/2`.
* The HC0 sandwich converges a.s. to `Q⁻¹ΩQ⁻¹ = [[2, −2], [−2, 10]]` (positive definite:
  diagonal positive and determinant 16 is proved; `Matrix.PosDef` is not stated), while the
  classical formula gives `σ²Q⁻¹ = [[5, −5], [−5, 10]]` (matrix arithmetic, not the limit of a
  formalized classical estimator). The classical asymptotic variance of the intercept is too
  large (5 vs 2) and the covariance is wrong; the slope variance happens to agree (10) because
  `z` is a balanced binary regressor.
-/
module

public import EconLean.Econometrics.Asymptotics.HC0Heteroskedastic

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

/-- `Ω = E[ε²xxᵀ]` for `ε = (1 + z)η`. -/
noncomputable def heteroΩpd : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 2, 2; 2, 2]

lemma hetero_sandwich_pd_det : (!![2, -2; -2, 10] : Matrix (Fin 2) (Fin 2) ℝ).det = 16 := by
  rw [Matrix.det_fin_two_of]; norm_num

/-- **The robust and classical limits differ**: `Q⁻¹ΩQ⁻¹ ≠ σ²Q⁻¹`. -/
lemma hetero_pd_ne : (!![2, -2; -2, 10] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![5, -5; -5, 10] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- **A heteroskedastic witness for `hc0Var_consistent` with a positive-definite limit.** With
`x = (1, z)`, `ε = (1 + z)η`: every hypothesis of `hc0Var_consistent` holds, `E[xxᵀ] = Q`,
`E[ε²xxᵀ] = Ω`, `E[ε²] = 5/2`, the HC0 sandwich converges a.s. to `[[2, −2], [−2, 10]]`, and the
classical `σ²Q⁻¹ = [[5, −5], [−5, 10]]`. -/
theorem hc0_hetero_witness_pd :
    let x : ℕ → (ℕ → Fin 4) → Fin 2 → ℝ := fun i ω => ![1, zOf (ω i)]
    let ε : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => (1 + zOf (ω i)) * ηOf (ω i)
    (Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[cellSeq] (fun ω => (x j ω, ε j ω))) ∧
    (∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω)) cellSeq cellSeq) ∧
    (∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) cellSeq) ∧
    (∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) cellSeq) ∧
    (∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂cellSeq = 0) ∧
    IsUnit (secondMoment cellSeq (x 0)).det ∧
    (∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) cellSeq) ∧
    (∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) cellSeq) ∧
    (∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c') cellSeq) ∧
    secondMoment cellSeq (x 0) = heteroQ ∧ robustMeat cellSeq (x 0) (ε 0) = heteroΩpd ∧
    ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 5 / 2 ∧
    (∀ᵐ ω ∂cellSeq, Tendsto (fun n => hc0Var x (fun i ω => x i ω ⬝ᵥ (0 : Fin 2 → ℝ) + ε i ω) n ω)
      atTop (𝓝 !![2, -2; -2, 10])) ∧
    (5 / 2 : ℝ) • heteroQ⁻¹ = !![5, -5; -5, 10] := by
  intro x ε
  have hg : Measurable (fun j : Fin 4 => (![1, zOf j], (1 + zOf j) * ηOf j)) := Measurable.of_discrete
  have hind : iIndepFun (fun i ω => (fun j : Fin 4 => (![1, zOf j], (1 + zOf j) * ηOf j)) (ω i))
      cellSeq :=
    iIndepFun_infinitePi (P := fun _ : ℕ => cell) fun _ => hg
  have hindep : Pairwise fun i j =>
      (fun ω => (x i ω, ε i ω)) ⟂ᵢ[cellSeq] (fun ω => (x j ω, ε j ω)) :=
    fun i j hij => hind.indepFun hij
  have hident : ∀ i, IdentDistrib (fun ω => (x i ω, ε i ω)) (fun ω => (x 0 ω, ε 0 ω))
      cellSeq cellSeq := fun i => by
    have he : IdentDistrib (fun ω : ℕ → Fin 4 => ω i) (fun ω => ω 0) cellSeq cellSeq :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        by rw [map_eval_cellSeq, map_eval_cellSeq]⟩
    exact he.comp hg
  have hxx : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b) cellSeq := fun a b =>
    integrable_cellSeq (fun j => ![1, zOf j] a * ![1, zOf j] b)
  have hxε : ∀ a, Integrable (fun ω => x 0 ω a * ε 0 ω) cellSeq := fun a =>
    integrable_cellSeq (fun j => ![1, zOf j] a * ((1 + zOf j) * ηOf j))
  have hexo : ∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂cellSeq = 0 := fun a => by
    refine (integral_cellSeq (fun j => ![1, zOf j] a * ((1 + zOf j) * ηOf j))).trans ?_
    fin_cases a <;> simp [zOf, ηOf]
  have hQ : secondMoment cellSeq (x 0) = heteroQ := by
    ext a b
    refine (integral_cellSeq (fun j => ![1, zOf j] a * ![1, zOf j] b)).trans ?_
    fin_cases a <;> fin_cases b <;> simp [zOf, heteroQ] <;> norm_num
  have hW : robustMeat cellSeq (x 0) (ε 0) = heteroΩpd := by
    ext a b
    refine (integral_cellSeq (fun j => ((1 + zOf j) * ηOf j) ^ 2 * ![1, zOf j] a * ![1, zOf j] b)).trans ?_
    fin_cases a <;> fin_cases b <;> simp [zOf, ηOf, heteroΩpd] <;> norm_num
  have hσ : ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 5 / 2 := by
    refine (integral_cellSeq (fun j => ((1 + zOf j) * ηOf j) ^ 2)).trans ?_
    simp [zOf, ηOf]; norm_num
  have hrank : IsUnit (secondMoment cellSeq (x 0)).det := by
    rw [hQ, heteroQ, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hεxx : ∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) cellSeq := fun a b =>
    integrable_cellSeq (fun j => ((1 + zOf j) * ηOf j) ^ 2 * ![1, zOf j] a * ![1, zOf j] b)
  have hεxxx : ∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) cellSeq :=
    fun a b c =>
      integrable_cellSeq (fun j => (1 + zOf j) * ηOf j * ![1, zOf j] a * ![1, zOf j] b * ![1, zOf j] c)
  have hxxxx : ∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c')
      cellSeq := fun a b c c' =>
    integrable_cellSeq (fun j => ![1, zOf j] a * ![1, zOf j] b * ![1, zOf j] c * ![1, zOf j] c')
  have hlim : heteroQ⁻¹ * heteroΩpd * heteroQ⁻¹ = !![2, -2; -2, 10] := by
    rw [heteroQ_inv, heteroΩpd, Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  refine ⟨hindep, hident, hxx, hxε, hexo, hrank, hεxx, hεxxx, hxxxx, hQ, hW, hσ, ?_, ?_⟩
  · have := hc0Var_consistent x ε 0 hindep hident hxx hxε hexo hrank hεxx hεxxx hxxxx
    rwa [hQ, hW, hlim] at this
  · rw [heteroQ_inv, Matrix.smul_of]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end Econ.Asymptotics
