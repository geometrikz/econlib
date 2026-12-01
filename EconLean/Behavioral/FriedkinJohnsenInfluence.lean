/-
# Friedkin–Johnsen: equilibrium opinions are weighted averages of initial opinions

References. N. E. Friedkin and E. C. Johnsen (1990), "Social Influence and
Opinions", *J. Math. Sociology* 15(3–4) (the "total influence" matrix
`(I - Λ T)⁻¹ (I - Λ)`) (cited descriptively; result numbers not checked).

**Setting.** As in `FriedkinJohnsen.lean`: row-stochastic `T`, susceptibilities
`0 ≤ a i ≤ ā < 1`, update `x i ↦ a i (T x) i + (1 - a i) x₀ i`.

**Results.**
* `fj_fix_unique`: for given initial opinions there is at most one equilibrium.
* `fj_influence`: there is a single row-stochastic **influence matrix** `W`
  (depending only on `T` and `a`) such that for every vector of initial
  opinions `x₀`, `W x₀` is an equilibrium and the only one. So every agent's final
  opinion is a weighted average of everyone's initial opinions, with weights
  that do not depend on those opinions. (`W` is `(I - Λ T)⁻¹ (I - Λ)`; that
  closed form is not formalized.)
-/
module

public import EconLean.Behavioral.FriedkinJohnsen
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ

namespace DeGroot

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **At most one equilibrium** for given initial opinions. -/
theorem fj_fix_unique {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1)
    {x₀ x y : ι → ℝ} (hx : fjStep T a x₀ x = x) (hy : fjStep T a x₀ y = y) : x = y := by
  have hc := fjStep_contracting hT ha0 haā hā hā1 x₀
  rw [hc.fixedPoint_unique hx, hc.fixedPoint_unique hy]

/-- **The influence matrix**: equilibrium opinions are `W x₀` for one row-stochastic `W`. -/
theorem fj_influence {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) :
    ∃ W : Matrix ι ι ℝ, IsStochastic W ∧ ∀ x₀ : ι → ℝ,
      fjStep T a x₀ (W *ᵥ x₀) = W *ᵥ x₀ ∧ ∀ x, fjStep T a x₀ x = x → x = W *ᵥ x₀ := by
  have ha1 : ∀ i, a i < 1 := fun i => (haā i).trans_lt hā1
  have hfix : ∀ x₀ : ι → ℝ, ∃ x, fjStep T a x₀ x = x := fun x₀ =>
    ⟨_, (fjStep_contracting hT ha0 haā hā hā1 x₀).fixedPoint_isFixedPt⟩
  choose F hF using hfix
  let W : Matrix ι ι ℝ := fun i j => F (Pi.single j 1) i
  -- `W x₀` is an equilibrium for `x₀`
  have hW : ∀ x₀ : ι → ℝ, fjStep T a x₀ (W *ᵥ x₀) = W *ᵥ x₀ := by
    intro x₀
    have hcol : ∀ j, fjStep T a (Pi.single j 1) (F (Pi.single j 1)) = F (Pi.single j 1) :=
      fun j => hF _
    have hWv : W *ᵥ x₀ = ∑ j, x₀ j • F (Pi.single j 1) := by
      ext i
      simp [W, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    funext i
    rw [hWv]
    simp only [fjStep, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    have hx0 : x₀ i = ∑ j, x₀ j * (Pi.single j (1 : ℝ) : ι → ℝ) i := by
      simp [Pi.single_apply]
    rw [hx0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (hcol j) i
    simp only [fjStep] at this
    linear_combination x₀ j * this
  refine ⟨W, ⟨fun i j => ?_, fun i => ?_⟩, fun x₀ => ⟨hW x₀, fun x hx =>
    fj_fix_unique hT ha0 haā hā hā1 hx (hW x₀)⟩⟩
  · refine (fj_fix_mem hT ha0 ha1 (hF (Pi.single j 1)) (lo := 0) (hi := 1) (fun k => ?_)
      (fun k => ?_) i).1
    · by_cases h : k = j <;> simp [h]
    · by_cases h : k = j <;> simp [h]
  · have h1 := hW (fun _ => 1)
    have hmem := fj_fix_mem hT ha0 ha1 h1 (lo := 1) (hi := 1) (fun _ => le_rfl)
      (fun _ => le_rfl) i
    have : (W *ᵥ fun _ => (1 : ℝ)) i = ∑ j, W i j := by simp [mulVec, dotProduct]
    linarith [hmem.1, hmem.2]

end DeGroot

end Econ
