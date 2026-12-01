/-
# Blanchard–Kahn in `n` dimensions with predetermined variables

Blanchard and Kahn (1980), "The Solution of Linear Difference Models under
Rational Expectations", Econometrica, Propositions 1–3; Sims (2002), "Solving
Linear Rational Expectations Models"; Galí, *Monetary Policy, Inflation and
the Business Cycle*, ch. 3 appendix.

**Setting.** A linear perfect-foresight system `z_{t+1} = M z_t` on a finite
index set `ι`. The coordinates satisfying `pred` are **predetermined** (their
date-0 values `k₀` are given, like capital), and the others are **jump**
variables (free at date 0, like consumption or inflation). A *solution* from
`k₀` is a bounded orbit whose predetermined coordinates start at `k₀`
(`IsSolution`). We assume `M` is diagonalizable over `ℝ`, `M P = P Λ` with `P`
invertible (`Diagonalization`), and has no unit roots, `|λᵢ| ≠ 1`.

**Results.**
* `isSolution_iff`: the solutions are exactly the paths
  `z_t = P Λᵗ x` with `x` supported on the **stable** eigenvalues
  (`|λᵢ| < 1`) and `L x = k₀`, where `L x = (P x)|_pred` is the map from
  stable modes to predetermined coordinates.
* `bk_iff`, **the Blanchard–Kahn theorem**: there is a **unique** solution
  for every initial condition `k₀` iff `L` is bijective (the rank condition).
* `card_eq_of_unique`, **the counting rule**: then the number of stable
  roots equals the number of predetermined variables. Equivalently, the
  number of unstable roots equals the number of jump variables.
* `no_solution_of_card_lt`: with fewer stable roots than predetermined
  variables, some initial condition admits **no** solution.
* `indeterminate_of_card_lt`, `solutions_infinite_of_card_lt`: with more
  stable roots than predetermined variables, every solution has another
  solution with the same initial condition, and in fact every solvable initial
  condition has infinitely many solutions (indeterminacy; the source of
  sunspot equilibria in the stochastic version).
* `exists_iff`: a given `k₀` admits a solution iff `k₀ ∈ range L`.
* `rank_failure`: the counting rule is necessary but **not sufficient**. With
  equal counts and a singular `L`, some `k₀` has no solution and `k₀ = 0` has
  two.
* Non-vacuity: `example_saddle`; `example_coupled` (a non-diagonal saddle with
  the saddle-path policy `c_t = -(2/3) k_t`); `example_nonexistence`;
  `example_indeterminacy`.

**Deviations.**
* Homogeneous, explicit form `z_{t+1} = M z_t`: no exogenous driving
  processes and no expectational errors. Blanchard–Kahn allow forcing
  `X_{t+1} = A X_t + γ Z_t`. Sims (2002) handles a possibly singular lead
  matrix `Γ₀ z_{t+1} = Γ₁ z_t + …` by the QZ decomposition. Neither is covered.
  Sims is cited for the counting logic only.
* Perfect foresight.
* `M` is diagonalizable over `ℝ` (real semisimple eigenvalues). This excludes
  complex stable roots (oscillatory saddles), common in practice.
  Blanchard–Kahn work with the Jordan form and complex roots.
* No unit roots, and bounded rather than non-explosive paths. Under the
  first two restrictions the two notions coincide. With unit roots and Jordan
  blocks they would differ.
* The rank condition is stated as bijectivity of `L`, the
  (predetermined rows × stable columns) block of `P`. The textbook statement
  uses the (unstable rows × jump columns) block of `Q = P⁻¹`. The two are
  equivalent by Jacobi's complementary-minor identity, which is not
  formalized here.
* "Equivalently, #unstable = #jump" in the counting rule is prose only. It
  follows from `hunit` and complementarity.

`Macro/NK/BlanchardKahn.lean` covers the all-jump case for general real `M`,
and `Macro/DSGE/SaddlePath.lean` the `2 × 2` case without a diagonalization
hypothesis.
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section

namespace Econ
namespace BKGeneral

open Matrix Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `z` is an **orbit** of `z_{t+1} = M z_t`. -/
def IsOrbit (M : Matrix ι ι ℝ) (z : ℕ → ι → ℝ) : Prop := ∀ t, z (t + 1) = M *ᵥ z t

/-- `z` is **bounded**. -/
def Bounded (z : ℕ → ι → ℝ) : Prop := ∃ B, ∀ t i, |z t i| ≤ B

/-- A **solution** from the predetermined initial condition `k₀`. -/
def IsSolution (M : Matrix ι ι ℝ) (pred : ι → Prop) (k₀ : {i // pred i} → ℝ)
    (z : ℕ → ι → ℝ) : Prop :=
  IsOrbit M z ∧ Bounded z ∧ ∀ j : {i // pred i}, z 0 j = k₀ j

/-- A **real diagonalization** `M P = P Λ` with `P Q = Q P = 1`, and no unit
roots. -/
structure Diagonalization (M : Matrix ι ι ℝ) where
  P : Matrix ι ι ℝ
  Q : Matrix ι ι ℝ
  lam : ι → ℝ
  hPQ : P * Q = 1
  hQP : Q * P = 1
  hM : M * P = P * diagonal lam
  hunit : ∀ i, |lam i| ≠ 1

variable {M : Matrix ι ι ℝ} (D : Diagonalization M) (pred : ι → Prop)

namespace Diagonalization

/-- The **stable** eigenvalues `|λᵢ| < 1`. -/
def Stable : Type _ := {i // |D.lam i| < 1}

instance : Fintype D.Stable := Subtype.fintype _

/-- Extend a vector of stable-mode coefficients by zero. -/
def ext (x : D.Stable → ℝ) : ι → ℝ := fun i => if h : |D.lam i| < 1 then x ⟨i, h⟩ else 0

theorem ext_add (x y : D.Stable → ℝ) : D.ext (x + y) = D.ext x + D.ext y := by
  funext i
  by_cases h : |D.lam i| < 1
  · simp [ext, h]; rfl
  · simp [ext, h]

theorem ext_smul (c : ℝ) (x : D.Stable → ℝ) : D.ext (c • x) = c • D.ext x := by
  funext i
  by_cases h : |D.lam i| < 1
  · simp [ext, h]; rfl
  · simp [ext, h]

theorem ext_injective : Function.Injective D.ext := by
  intro x y h
  funext s
  have := congrFun h s.1
  simp only [ext, s.2, dite_true] at this
  exact this

/-- The path generated by stable-mode coefficients `x`: `z_t = P Λᵗ x`. -/
def path (x : D.Stable → ℝ) : ℕ → ι → ℝ := fun t => D.P *ᵥ fun i => D.lam i ^ t * D.ext x i

/-- The map from stable modes to predetermined coordinates, `x ↦ (P x)|_pred`. -/
def L : (D.Stable → ℝ) →ₗ[ℝ] ({i // pred i} → ℝ) where
  toFun x j := (D.P *ᵥ D.ext x) j
  map_add' x y := by funext j; simp [D.ext_add, mulVec_add]
  map_smul' c x := by funext j; simp [D.ext_smul, mulVec_smul]

theorem QM : D.Q * M = diagonal D.lam * D.Q := by
  calc D.Q * M = D.Q * M * (D.P * D.Q) := by rw [D.hPQ, Matrix.mul_one]
    _ = D.Q * (M * D.P) * D.Q := by simp only [Matrix.mul_assoc]
    _ = D.Q * D.P * diagonal D.lam * D.Q := by rw [D.hM]; simp only [Matrix.mul_assoc]
    _ = diagonal D.lam * D.Q := by rw [D.hQP, Matrix.one_mul]

theorem path_isOrbit (x : D.Stable → ℝ) : IsOrbit M (D.path x) := by
  intro t
  simp only [path]
  rw [mulVec_mulVec, D.hM, ← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal, pow_succ]
  ring

theorem path_bounded (x : D.Stable → ℝ) : Bounded (D.path x) := by
  refine ⟨∑ i, ∑ j, |D.P i j| * |D.ext x j|, fun t i => ?_⟩
  have hu : ∀ j, |D.lam j ^ t * D.ext x j| ≤ |D.ext x j| := by
    intro j
    by_cases h : |D.lam j| < 1
    · rw [abs_mul, abs_pow]
      have : |D.lam j| ^ t ≤ 1 := pow_le_one₀ (abs_nonneg _) h.le
      nlinarith [abs_nonneg (D.ext x j), pow_nonneg (abs_nonneg (D.lam j)) t]
    · simp [ext, h]
  calc |D.path x t i| = |∑ j, D.P i j * (D.lam j ^ t * D.ext x j)| := rfl
    _ ≤ ∑ j, |D.P i j * (D.lam j ^ t * D.ext x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |D.P i j| * |D.ext x j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    _ ≤ ∑ i, ∑ j, |D.P i j| * |D.ext x j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |D.P i j| * |D.ext x j|)
          (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)

theorem path_zero (x : D.Stable → ℝ) : D.path x 0 = D.P *ᵥ D.ext x := by
  simp [path]

theorem path_injective : Function.Injective D.path := by
  intro x y h
  have h0 := congrFun h 0
  rw [path_zero, path_zero] at h0
  have := congrArg (fun v => D.Q *ᵥ v) h0
  simp only [mulVec_mulVec, D.hQP, one_mulVec] at this
  exact D.ext_injective this

theorem path_isSolution (x : D.Stable → ℝ) :
    IsSolution M pred (D.L pred x) (D.path x) :=
  ⟨D.path_isOrbit x, D.path_bounded x, fun j => by rw [path_zero]; rfl⟩

/-- **Every bounded orbit is generated by stable modes.** -/
theorem eq_path_of_bounded {z : ℕ → ι → ℝ} (hz : IsOrbit M z) (hb : Bounded z) :
    ∃ x, z = D.path x := by
  set w0 := D.Q *ᵥ z 0 with hw0
  have hw : ∀ t, D.Q *ᵥ z t = fun i => D.lam i ^ t * w0 i := by
    intro t
    induction t with
    | zero => funext i; simp [hw0]
    | succ t ih =>
      rw [hz t, mulVec_mulVec, D.QM, ← mulVec_mulVec, ih]
      funext i
      rw [mulVec_diagonal, pow_succ]
      ring
  have hzt : ∀ t, z t = D.P *ᵥ (D.Q *ᵥ z t) := fun t => by
    rw [mulVec_mulVec, D.hPQ, one_mulVec]
  -- unstable modes have zero coefficient
  obtain ⟨B, hB⟩ := hb
  have hzero : ∀ i, ¬|D.lam i| < 1 → w0 i = 0 := by
    intro i hi
    by_contra hne
    have hgt : 1 < |D.lam i| := lt_of_le_of_ne (not_lt.mp hi) (D.hunit i).symm
    set C := ∑ j, |D.Q i j| * |B| with hC
    have hbound : ∀ t, |D.lam i| ^ t * |w0 i| ≤ C := by
      intro t
      have := congrFun (hw t) i
      rw [← abs_pow, ← abs_mul, ← this]
      calc |(D.Q *ᵥ z t) i| ≤ ∑ j, |D.Q i j * z t j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |D.Q i j| * |B| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hB t j).trans (le_abs_self B)) (abs_nonneg _)
    have hpos : 0 < |w0 i| := abs_pos.mpr hne
    have htend : Tendsto (fun t : ℕ => |D.lam i| ^ t * |w0 i|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hpos
    obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop C).exists
    exact absurd (hbound t) (not_le.mpr ht)
  refine ⟨fun s => w0 s.1, ?_⟩
  funext t
  rw [hzt t, hw t]
  simp only [path]
  congr 1
  funext i
  by_cases h : |D.lam i| < 1
  · simp [ext, h]
  · simp [ext, h, hzero i h]

/-- **Characterization of solutions**: `z` solves the system from `k₀` iff
`z = P Λᵗ x` for stable-mode coefficients `x` with `L x = k₀`. -/
theorem isSolution_iff (k₀ : {i // pred i} → ℝ) (z : ℕ → ι → ℝ) :
    IsSolution M pred k₀ z ↔ ∃ x, D.L pred x = k₀ ∧ z = D.path x := by
  constructor
  · rintro ⟨hz, hb, h0⟩
    obtain ⟨x, rfl⟩ := D.eq_path_of_bounded hz hb
    refine ⟨x, ?_, rfl⟩
    funext j
    rw [← h0 j, path_zero]
    rfl
  · rintro ⟨x, rfl, rfl⟩
    exact D.path_isSolution pred x

/-- **The Blanchard–Kahn theorem**: a unique solution exists for every
initial condition of the predetermined variables iff the map from stable modes
to predetermined coordinates is bijective. -/
theorem bk_iff :
    (∀ k₀ : {i // pred i} → ℝ, ∃! z, IsSolution M pred k₀ z) ↔ Function.Bijective (D.L pred) := by
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun k₀ => ?_⟩
    · obtain ⟨z, -, huniq⟩ := h (D.L pred x)
      have e1 := huniq _ (D.path_isSolution pred x)
      have e2 := huniq _ (hxy ▸ D.path_isSolution pred y)
      exact D.path_injective (e1.trans e2.symm)
    · obtain ⟨z, hz, -⟩ := h k₀
      obtain ⟨x, hx, -⟩ := (D.isSolution_iff pred k₀ z).1 hz
      exact ⟨x, hx⟩
  · intro hbij k₀
    obtain ⟨x, hx⟩ := hbij.2 k₀
    refine ⟨D.path x, (D.isSolution_iff pred k₀ _).2 ⟨x, hx, rfl⟩, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (D.isSolution_iff pred k₀ z).1 hz
    rw [hbij.1 (hy.trans hx.symm)]

/-- **The counting rule**: determinacy forces as many stable roots as
predetermined variables. -/
theorem card_eq_of_unique [DecidablePred pred] (h : ∀ k₀ : {i // pred i} → ℝ, ∃! z, IsSolution M pred k₀ z) :
    Fintype.card D.Stable = Fintype.card {i // pred i} := by
  have hbij := (D.bk_iff pred).1 h
  have h1 := LinearMap.finrank_le_finrank_of_injective hbij.1
  have h2 := LinearMap.finrank_le_finrank_of_surjective hbij.2
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- **Too few stable roots: no solution** for some initial condition. -/
theorem no_solution_of_card_lt [DecidablePred pred] (h : Fintype.card D.Stable < Fintype.card {i // pred i}) :
    ∃ k₀ : {i // pred i} → ℝ, ¬∃ z, IsSolution M pred k₀ z := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (D.L pred) := fun k₀ => by
    obtain ⟨z, hz⟩ := hall k₀
    obtain ⟨x, hx, -⟩ := (D.isSolution_iff pred k₀ z).1 hz
    exact ⟨x, hx⟩
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- **Too many stable roots: indeterminacy.** Every solution has another
solution with the same initial condition. -/
theorem indeterminate_of_card_lt [DecidablePred pred] (h : Fintype.card {i // pred i} < Fintype.card D.Stable)
    {k₀ : {i // pred i} → ℝ} {z : ℕ → ι → ℝ} (hz : IsSolution M pred k₀ z) :
    ∃ z', z' ≠ z ∧ IsSolution M pred k₀ z' := by
  obtain ⟨x, hx, rfl⟩ := (D.isSolution_iff pred k₀ z).1 hz
  have hker : LinearMap.ker (D.L pred) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card]; exact h)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨D.path (x + y), fun he => hy0 ?_, (D.isSolution_iff pred k₀ _).2 ⟨x + y, ?_, rfl⟩⟩
  · have := D.path_injective he
    simpa using this
  · rw [map_add, hx, LinearMap.mem_ker.mp hy, add_zero]

/-- **Indeterminacy, full form**: with more stable roots than predetermined
variables, every initial condition that admits a solution admits infinitely
many (the free initial jump values that become sunspot equilibria in the
stochastic version). -/
theorem solutions_infinite_of_card_lt [DecidablePred pred]
    (h : Fintype.card {i // pred i} < Fintype.card D.Stable)
    {k₀ : {i // pred i} → ℝ} (hex : ∃ z, IsSolution M pred k₀ z) :
    {z | IsSolution M pred k₀ z}.Infinite := by
  obtain ⟨z, hz⟩ := hex
  obtain ⟨x, hx, -⟩ := (D.isSolution_iff pred k₀ z).1 hz
  have hker : LinearMap.ker (D.L pred) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card]; exact h)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  refine Set.infinite_of_injective_forall_mem (f := fun c : ℝ => D.path (x + c • y))
    (fun c c' hc => ?_) (fun c => ?_)
  · have h1 := D.path_injective hc
    have h2 : c • y = c' • y := add_left_cancel h1
    exact smul_left_injective ℝ hy0 h2
  · show IsSolution M pred k₀ _
    refine (D.isSolution_iff pred k₀ _).2 ⟨x + c • y, ?_, rfl⟩
    rw [map_add, map_smul, hx, LinearMap.mem_ker.mp hy, smul_zero, add_zero]

/-- **Existence for a given initial condition** iff `k₀` lies in the range of
`L`. -/
theorem exists_iff (k₀ : {i // pred i} → ℝ) :
    (∃ z, IsSolution M pred k₀ z) ↔ k₀ ∈ LinearMap.range (D.L pred) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx, -⟩ := (D.isSolution_iff pred k₀ z).1 hz
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨D.path x, D.path_isSolution pred x |> fun h => hx ▸ h⟩

/-- **The counting rule is not sufficient**: if the stable roots and the
predetermined variables are equal in number but the rank condition fails,
then some initial condition admits no solution, and the zero initial
condition admits two distinct solutions. -/
theorem rank_failure [DecidablePred pred]
    (hcard : Fintype.card D.Stable = Fintype.card {i // pred i})
    (hL : ¬Function.Bijective (D.L pred)) :
    (∃ k₀ : {i // pred i} → ℝ, ¬∃ z, IsSolution M pred k₀ z) ∧
      ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsSolution M pred 0 z₁ ∧ IsSolution M pred 0 z₂ := by
  have H : Module.finrank ℝ (D.Stable → ℝ) = Module.finrank ℝ ({i // pred i} → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card]; exact hcard
  have hiff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank H (f := D.L pred)
  have hni : ¬Function.Injective (D.L pred) := fun hi => hL ⟨hi, hiff.1 hi⟩
  have hns : ¬Function.Surjective (D.L pred) := fun hs => hL ⟨hiff.2 hs, hs⟩
  refine ⟨?_, ?_⟩
  · by_contra hall
    push Not at hall
    exact hns fun k₀ => (D.exists_iff pred k₀).1 (hall k₀)
  · rw [← LinearMap.ker_eq_bot] at hni
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hni
    refine ⟨D.path 0, D.path y, fun he => hy0 (D.path_injective he).symm, ?_, ?_⟩
    · exact (D.isSolution_iff pred 0 _).2 ⟨0, map_zero _, rfl⟩
    · exact (D.isSolution_iff pred 0 _).2 ⟨y, LinearMap.mem_ker.mp hy, rfl⟩

end Diagonalization

/-- **Non-vacuity**: the saddle `z_{t+1} = diag(1/2, 2) z_t` with the first
coordinate predetermined has a unique solution from every initial condition
(one stable root, one predetermined variable). -/
theorem example_saddle :
    ∃ _ : Diagonalization (diagonal ![(1 / 2 : ℝ), 2]),
      ∀ k₀ : {i : Fin 2 // i = 0} → ℝ,
        ∃! z, IsSolution (diagonal ![(1 / 2 : ℝ), 2]) (fun i => i = 0) k₀ z := by
  let D : Diagonalization (diagonal ![(1 / 2 : ℝ), 2]) :=
    { P := 1, Q := 1, lam := ![1 / 2, 2], hPQ := by simp, hQP := by simp,
      hM := by simp,
      hunit := fun i => by fin_cases i <;> norm_num }
  refine ⟨D, (D.bk_iff _).2 ⟨fun x y hxy => ?_, fun k₀ => ?_⟩⟩
  · funext s
    have hs : s.1 = 0 := by
      obtain ⟨i, hi⟩ := s
      fin_cases i
      · rfl
      · exfalso; norm_num [D] at hi
    have := congrFun hxy ⟨0, rfl⟩
    simp only [Diagonalization.L, LinearMap.coe_mk, AddHom.coe_mk, D, one_mulVec,
      Diagonalization.ext] at this
    have h0 : |(![1 / 2, 2] : Fin 2 → ℝ) 0| < 1 := by norm_num
    simp only [h0, dite_true] at this
    have e : s = ⟨0, h0⟩ := Subtype.ext hs
    rw [e]; exact this
  · have h0 : |(![1 / 2, 2] : Fin 2 → ℝ) 0| < 1 := by norm_num
    refine ⟨fun _ => k₀ ⟨0, rfl⟩, ?_⟩
    funext j
    obtain ⟨j, hj⟩ := j
    subst hj
    simp only [Diagonalization.L, LinearMap.coe_mk, AddHom.coe_mk, D, one_mulVec,
      Diagonalization.ext, h0, dite_true]

/-- In the two-variable examples (`λ = (1/2, 2)`) the only stable mode is the
first. -/
theorem stable_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (D : Diagonalization M)
    (hl : D.lam = ![1 / 2, 2]) (s : D.Stable) : s.1 = 0 := by
  obtain ⟨i, hi⟩ := s
  fin_cases i
  · rfl
  · exfalso; rw [hl] at hi; norm_num at hi

theorem card_stable_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (D : Diagonalization M)
    (hl : D.lam = ![1 / 2, 2]) : Fintype.card D.Stable = 1 :=
  Fintype.card_eq_one_iff.2 ⟨⟨0, by rw [hl]; norm_num⟩, fun s =>
    Subtype.ext (stable_eq_zero D hl s)⟩

/-- The diagonal saddle `diag(1/2, 2)` with `P = Q = 1`. -/
def saddleD : Diagonalization (diagonal ![(1 / 2 : ℝ), 2]) :=
  { P := 1, Q := 1, lam := ![1 / 2, 2], hPQ := by simp, hQP := by simp,
    hM := by simp,
    hunit := fun i => by fin_cases i <;> norm_num }

/-- **Non-vacuity of non-existence**: both coordinates predetermined, one
stable root. Some initial condition admits no bounded path. -/
theorem example_nonexistence :
    ∃ k₀ : {_i : Fin 2 // True} → ℝ,
      ¬∃ z, IsSolution (diagonal ![(1 / 2 : ℝ), 2]) (fun _ => True) k₀ z :=
  saddleD.no_solution_of_card_lt _ (by rw [card_stable_eq_one saddleD rfl]; simp)

/-- **Non-vacuity of indeterminacy**: no predetermined variable, one stable
root. Infinitely many bounded paths. -/
theorem example_indeterminacy :
    {z | IsSolution (diagonal ![(1 / 2 : ℝ), 2]) (fun _ => False) (fun _ => 0) z}.Infinite :=
  saddleD.solutions_infinite_of_card_lt _
    (by rw [card_stable_eq_one saddleD rfl]; simp)
    ⟨saddleD.path 0, (saddleD.isSolution_iff _ _ _).2 ⟨0, funext fun j => j.2.elim, rfl⟩⟩

/-- A **coupled** saddle: `k_{t+1} = k_t / 2`, `c_{t+1} = k_t + 2 c_t`. -/
def coupledM : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1, 2]

/-- Its diagonalization: eigenvectors `(3, -2)` for `1/2` and `(0, 1)` for `2`. -/
def coupledD : Diagonalization coupledM :=
  { P := !![3, 0; -2, 1], Q := !![1 / 3, 0; 2 / 3, 1], lam := ![1 / 2, 2],
    hPQ := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    hQP := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    hM := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [coupledM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    hunit := fun i => by fin_cases i <;> norm_num }

/-- **Non-vacuity with a genuine policy function**: the coupled saddle with
`k` predetermined has a unique solution from every `k₀`, and on it the jump
variable follows the saddle-path policy `c_t = -(2/3) k_t`. -/
theorem example_coupled :
    (∀ k₀ : {i : Fin 2 // i = 0} → ℝ, ∃! z, IsSolution coupledM (fun i => i = 0) k₀ z) ∧
      ∀ (k₀ : {i : Fin 2 // i = 0} → ℝ) z, IsSolution coupledM (fun i => i = 0) k₀ z →
        ∀ t, z t 1 = -(2 / 3) * z t 0 := by
  have h0 : |coupledD.lam 0| < 1 := by norm_num [coupledD]
  have h1 : ¬|coupledD.lam 1| < 1 := by norm_num [coupledD]
  have hL : ∀ x, coupledD.L (fun i => i = 0) x ⟨0, rfl⟩ = 3 * x ⟨0, h0⟩ := by
    intro x
    have hP : coupledD.P = !![3, 0; -2, 1] := rfl
    simp only [Diagonalization.L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Diagonalization.ext, h0, h1, dite_true, dite_false, hP]
    simp
  have hs : ∀ s : coupledD.Stable, s = ⟨0, h0⟩ := fun s =>
    Subtype.ext (stable_eq_zero coupledD rfl s)
  refine ⟨(coupledD.bk_iff _).2 ⟨fun x y hxy => ?_, fun k₀ => ?_⟩, ?_⟩
  · funext s
    rw [hs s]
    have := congrFun hxy ⟨0, rfl⟩
    rw [hL, hL] at this
    linarith
  · refine ⟨fun _ => k₀ ⟨0, rfl⟩ / 3, ?_⟩
    funext j
    obtain ⟨j, hj⟩ := j
    subst hj
    rw [hL]
    ring
  · intro k₀ z hz t
    obtain ⟨x, -, rfl⟩ := (coupledD.isSolution_iff _ k₀ z).1 hz
    simp [Diagonalization.path, coupledD, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Diagonalization.ext]
    ring

end BKGeneral
end Econ
