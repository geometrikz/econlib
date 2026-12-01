/-
# Friedkin–Johnsen opinion dynamics: stubborn agents and persistent disagreement

References. N. E. Friedkin and E. C. Johnsen (1990), "Social Influence and
Opinions", *J. Math. Sociology* 15(3–4); M. O. Jackson (2008), *Social and
Economic Networks*, §8.3 (cited descriptively; result numbers not checked
against the text).

**Model.** As in `DeGroot.lean`, agents `ι` (finite) listen to each other through
a row-stochastic matrix `T`. Each agent `i` also stays anchored to its initial
opinion `x₀ i`: with susceptibility `a i ∈ [0, 1]` it updates
`x i ↦ a i (T x) i + (1 - a i) x₀ i` (`fjStep`). For convergence all
susceptibilities lie in `[0, ā]` for some `ā < 1` (on finitely many agents, the
same as every agent being partly stubborn, `a i < 1`).

**Results.**
* `fjStep_lipschitz`, `fjStep_contracting`: the update is an `ā`-contraction
  in the sup norm.
* `fj_converges`: there is a unique equilibrium opinion vector
  `x = a T x + (1 - a) x₀`, and from any starting opinions the iterates
  converge to it.
* `fj_fix_mem`: equilibrium opinions stay within the range of initial
  opinions (this needs only `a i < 1` for each `i`).
* `swap_disagree`: unlike DeGroot learning, consensus can fail: two agents who
  each listen only to the other, both with susceptibility `1/2`, starting at
  `1` and `0` settle at `2/3` and `1/3`.

Not covered: fully susceptible agents (`a i = 1`) connected to stubborn ones,
the closed form `x = (I - Λ T)⁻¹ (I - Λ) x₀`, and general non-consensus results.
-/
module

public import EconLean.Behavioral.DeGroot
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

noncomputable section

namespace Econ

namespace DeGroot

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- One Friedkin–Johnsen update with susceptibilities `a` and initial opinions `x₀`. -/
def fjStep (T : Matrix ι ι ℝ) (a x₀ : ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => a i * (T *ᵥ x) i + (1 - a i) * x₀ i

theorem fjStep_lipschitz {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (x₀ x y : ι → ℝ) :
    dist (fjStep T a x₀ x) (fjStep T a x₀ y) ≤ ā * dist x y := by
  rw [dist_pi_le_iff (mul_nonneg hā dist_nonneg)]
  intro i
  have hd : ∀ j, |(x - y) j| ≤ dist x y := fun j => by
    rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist x y j
  have hup := hT.mulVec_le (p := x - y) (fun j => (abs_le.1 (hd j)).2) i
  have hlo := hT.le_mulVec (p := x - y) (fun j => (abs_le.1 (hd j)).1) i
  rw [mulVec_sub] at hup hlo
  simp only [Pi.sub_apply] at hup hlo
  rw [Real.dist_eq, fjStep, fjStep]
  have : a i * (T *ᵥ x) i + (1 - a i) * x₀ i - (a i * (T *ᵥ y) i + (1 - a i) * x₀ i) =
      a i * ((T *ᵥ x) i - (T *ᵥ y) i) := by ring
  rw [this, abs_mul, abs_of_nonneg (ha0 i)]
  calc a i * |(T *ᵥ x) i - (T *ᵥ y) i| ≤ a i * dist x y :=
        mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, hup⟩) (ha0 i)
    _ ≤ ā * dist x y := mul_le_mul_of_nonneg_right (haā i) dist_nonneg

theorem fjStep_contracting {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) (x₀ : ι → ℝ) :
    ContractingWith ⟨ā, hā⟩ (fjStep T a x₀) :=
  ⟨by exact_mod_cast hā1, LipschitzWith.of_dist_le_mul fun x y =>
    fjStep_lipschitz hT ha0 haā hā x₀ x y⟩

/-- **Convergence of Friedkin–Johnsen dynamics**: there is a unique equilibrium
opinion vector, and the dynamics converge to it from any starting opinions. -/
theorem fj_converges {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ} {ā : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haā : ∀ i, a i ≤ ā) (hā : 0 ≤ ā) (hā1 : ā < 1) (x₀ : ι → ℝ) :
    ∃! x : ι → ℝ, fjStep T a x₀ x = x ∧
      ∀ y, Tendsto (fun t => (fjStep T a x₀)^[t] y) atTop (𝓝 x) := by
  have hc := fjStep_contracting hT ha0 haā hā hā1 x₀
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨hc.fixedPoint_isFixedPt, fun y =>
    hc.tendsto_iterate_fixedPoint y⟩, fun x hx => hc.fixedPoint_unique hx.1⟩

/-- **Equilibrium opinions lie within the range of initial opinions.** -/
theorem fj_fix_mem {T : Matrix ι ι ℝ} (hT : IsStochastic T) {a : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i < 1) {x₀ x : ι → ℝ} (hx : fjStep T a x₀ x = x)
    {lo hi : ℝ} (hlo : ∀ j, lo ≤ x₀ j) (hhi : ∀ j, x₀ j ≤ hi) (i : ι) :
    lo ≤ x i ∧ x i ≤ hi := by
  have hne : (univ : Finset ι).Nonempty := ⟨i, mem_univ i⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ x hne
  obtain ⟨n, -, hn⟩ := exists_min_image univ x hne
  have hM : x m ≤ hi := by
    have h1 := hT.mulVec_le (p := x) (fun j => hm j (mem_univ j)) m
    have h2 := congrFun hx m
    simp only [fjStep] at h2
    have h3 : (1 - a m) * x m ≤ (1 - a m) * hi := by
      nlinarith [ha0 m, ha1 m, hhi m]
    exact le_of_mul_le_mul_left h3 (by linarith [ha1 m])
  have hN : lo ≤ x n := by
    have h1 := hT.le_mulVec (p := x) (fun j => hn j (mem_univ j)) n
    have h2 := congrFun hx n
    simp only [fjStep] at h2
    have h3 : (1 - a n) * lo ≤ (1 - a n) * x n := by
      nlinarith [ha0 n, ha1 n, hlo n]
    exact le_of_mul_le_mul_left h3 (by linarith [ha1 n])
  exact ⟨hN.trans (hn i (mem_univ i)), (hm i (mem_univ i)).trans hM⟩

/-- **Persistent disagreement**: two agents listening only to each other, both with
susceptibility `1/2`, from opinions `1` and `0` converge to `2/3` and `1/3`. -/
theorem swap_disagree :
    ∀ y, Tendsto (fun t => (fjStep swap (fun _ => 1 / 2) ![1, 0])^[t] y) atTop
      (𝓝 ![2 / 3, 1 / 3]) := by
  have hT := swap_stochastic
  have hc := fjStep_contracting hT (a := fun _ => 1 / 2) (ā := 1 / 2) (fun _ => by norm_num)
    (fun _ => le_rfl) (by norm_num) (by norm_num) ![1, 0]
  have hfix : fjStep swap (fun _ => 1 / 2) ![1, 0] ![2 / 3, 1 / 3] = ![2 / 3, 1 / 3] := by
    ext i
    fin_cases i <;> simp [fjStep, swap, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  intro y
  rw [hc.fixedPoint_unique hfix]
  exact hc.tendsto_iterate_fixedPoint y

end DeGroot

end Econ
