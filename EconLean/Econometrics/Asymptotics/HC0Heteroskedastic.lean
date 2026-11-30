/-
# A heteroskedastic witness for the HC0 consistency theorem

White (1980); Hayashi, *Econometrics* (2000), §2.5–2.6.

`hc0_witness` (in `HC0Consistency`) is homoskedastic. Here is an i.i.d. sample in which the
robust and classical asymptotic variances differ.

* Each observation draws a cell `j ∈ Fin 4` uniformly. The cell fixes a regressor
  `z ∈ {0, 1}` (Bernoulli(1/2)) and a sign `η ∈ {±1}` (Rademacher, independent of `z`).
* The regressors are `x = (1, z)` and the error is `ε = z·η`, so (informally, from the cell
  table; only `E[xε] = 0` is formalized) `E[ε | z] = 0` and `Var(ε | z) = z`: the errors are
  conditionally heteroskedastic.
* `Q = E[xxᵀ] = [[1, ½], [½, ½]]` and `Ω = E[ε²xxᵀ] = [[½, ½], [½, ½]]`, while
  `σ² = E[ε²] = ½`, so `Ω ≠ σ²Q` (`hetero_meat_ne`).
* The HC0 sandwich converges a.s. to `Q⁻¹ΩQ⁻¹ = [[0, 0], [0, 2]]`, while the classical formula
  gives `σ²Q⁻¹ = [[1, −1], [−1, 2]]` (`hc0_hetero_witness`; the last is matrix arithmetic, not the
  limit of a formalized classical estimator).

The sequence of cells lives on `Measure.infinitePi` of the uniform law, so observations are
genuinely i.i.d.
-/
module

public import EconLean.Econometrics.Asymptotics.HC0Consistency
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace Econ.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

/-- The uniform law on the four cells. -/
noncomputable abbrev cell : Measure (Fin 4) := uniformOn Set.univ

/-- The regressor `z` in each cell. -/
def zOf : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- The sign `η` in each cell. -/
def ηOf : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The i.i.d. sequence of cells. -/
noncomputable abbrev cellSeq : Measure (ℕ → Fin 4) := Measure.infinitePi fun _ : ℕ => cell

lemma cell_real_singleton (j : Fin 4) : cell.real {j} = 1 / 4 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp

lemma integral_cell (f : Fin 4 → ℝ) : ∫ j, f j ∂cell = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [cell_real_singleton, Fin.sum_univ_four, smul_eq_mul]
  ring

lemma map_eval_cellSeq (i : ℕ) : cellSeq.map (fun ω => ω i) = cell :=
  Measure.infinitePi_map_eval _ i

lemma integral_cellSeq (f : Fin 4 → ℝ) :
    ∫ ω, f (ω 0) ∂cellSeq = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [← integral_map (φ := fun ω : ℕ → Fin 4 => ω 0) (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable, map_eval_cellSeq, integral_cell]

lemma integrable_cellSeq (f : Fin 4 → ℝ) : Integrable (fun ω : ℕ → Fin 4 => f (ω 0)) cellSeq := by
  have h : Integrable f (cellSeq.map (fun ω => ω 0)) := by
    rw [map_eval_cellSeq]; exact Integrable.of_finite
  exact (integrable_map_measure h.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp h

/-- `Q = E[xxᵀ]` for `x = (1, z)`. -/
noncomputable def heteroQ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1 / 2]

/-- `Ω = E[ε²xxᵀ]` for `ε = zη`. -/
noncomputable def heteroΩ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

lemma heteroQ_inv : heteroQ⁻¹ = !![2, -2; -2, 4] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [heteroQ, Matrix.mul_fin_two, Matrix.one_fin_two]
  norm_num

/-- **The robust and classical variances differ**: `Ω ≠ σ²Q` with `σ² = E[ε²] = ½`. -/
lemma hetero_meat_ne : heteroΩ ≠ (1 / 2 : ℝ) • heteroQ := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [heteroΩ, heteroQ] at this

/-- **A heteroskedastic witness for `hc0Var_consistent`.** With `x = (1, z)`, `ε = zη` as in
the module docstring:
* every hypothesis of `hc0Var_consistent` holds;
* `E[xxᵀ] = Q`, `E[ε²xxᵀ] = Ω` and `E[ε²] = ½`;
* the HC0 sandwich converges a.s. to `Q⁻¹ΩQ⁻¹ = [[0, 0], [0, 2]]`;
* this differs from the classical `σ²Q⁻¹ = [[1, −1], [−1, 2]]`. -/
theorem hc0_hetero_witness :
    let x : ℕ → (ℕ → Fin 4) → Fin 2 → ℝ := fun i ω => ![1, zOf (ω i)]
    let ε : ℕ → (ℕ → Fin 4) → ℝ := fun i ω => zOf (ω i) * ηOf (ω i)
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
    secondMoment cellSeq (x 0) = heteroQ ∧ robustMeat cellSeq (x 0) (ε 0) = heteroΩ ∧
    ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 1 / 2 ∧
    (∀ᵐ ω ∂cellSeq, Tendsto (fun n => hc0Var x (fun i ω => x i ω ⬝ᵥ (0 : Fin 2 → ℝ) + ε i ω) n ω)
      atTop (𝓝 !![0, 0; 0, 2])) ∧
    (1 / 2 : ℝ) • heteroQ⁻¹ = !![1, -1; -1, 2] := by
  intro x ε
  have hg : Measurable (fun j : Fin 4 => (![1, zOf j], zOf j * ηOf j)) := Measurable.of_discrete
  have hind : iIndepFun (fun i ω => (fun j : Fin 4 => (![1, zOf j], zOf j * ηOf j)) (ω i))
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
    integrable_cellSeq (fun j => ![1, zOf j] a * (zOf j * ηOf j))
  have hexo : ∀ a, ∫ ω, x 0 ω a * ε 0 ω ∂cellSeq = 0 := fun a => by
    refine (integral_cellSeq (fun j => ![1, zOf j] a * (zOf j * ηOf j))).trans ?_
    fin_cases a <;> simp [zOf, ηOf]
  have hQ : secondMoment cellSeq (x 0) = heteroQ := by
    ext a b
    refine (integral_cellSeq (fun j => ![1, zOf j] a * ![1, zOf j] b)).trans ?_
    fin_cases a <;> fin_cases b <;> simp [zOf, heteroQ] <;> norm_num
  have hW : robustMeat cellSeq (x 0) (ε 0) = heteroΩ := by
    ext a b
    refine (integral_cellSeq (fun j => (zOf j * ηOf j) ^ 2 * ![1, zOf j] a * ![1, zOf j] b)).trans ?_
    fin_cases a <;> fin_cases b <;> simp [zOf, ηOf, heteroΩ] <;> norm_num
  have hσ : ∫ ω, ε 0 ω ^ 2 ∂cellSeq = 1 / 2 := by
    refine (integral_cellSeq (fun j => (zOf j * ηOf j) ^ 2)).trans ?_
    simp [zOf, ηOf]; norm_num
  have hrank : IsUnit (secondMoment cellSeq (x 0)).det := by
    rw [hQ, heteroQ, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hεxx : ∀ a b, Integrable (fun ω => ε 0 ω ^ 2 * x 0 ω a * x 0 ω b) cellSeq := fun a b =>
    integrable_cellSeq (fun j => (zOf j * ηOf j) ^ 2 * ![1, zOf j] a * ![1, zOf j] b)
  have hεxxx : ∀ a b c, Integrable (fun ω => ε 0 ω * x 0 ω a * x 0 ω b * x 0 ω c) cellSeq :=
    fun a b c =>
      integrable_cellSeq (fun j => zOf j * ηOf j * ![1, zOf j] a * ![1, zOf j] b * ![1, zOf j] c)
  have hxxxx : ∀ a b c c', Integrable (fun ω => x 0 ω a * x 0 ω b * x 0 ω c * x 0 ω c')
      cellSeq := fun a b c c' =>
    integrable_cellSeq (fun j => ![1, zOf j] a * ![1, zOf j] b * ![1, zOf j] c * ![1, zOf j] c')
  have hlim : heteroQ⁻¹ * heteroΩ * heteroQ⁻¹ = !![0, 0; 0, 2] := by
    rw [heteroQ_inv, heteroΩ, Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  refine ⟨hindep, hident, hxx, hxε, hexo, hrank, hεxx, hεxxx, hxxxx, hQ, hW, hσ, ?_, ?_⟩
  · have := hc0Var_consistent x ε 0 hindep hident hxx hxε hexo hrank hεxx hεxxx hxxxx
    rwa [hQ, hW, hlim] at this
  · rw [heteroQ_inv, Matrix.smul_of]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end Econ.Asymptotics
