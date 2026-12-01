/-
# Sequence-space Jacobians of heterogeneous-agent blocks: the fake-news algorithm

Auclert, Bardóczy, Rognlie and Straub (2021), "Using the Sequence-Space
Jacobian to Solve and Estimate Heterogeneous-Agent Models", Econometrica,
Section 3 (the fake-news algorithm).

**The micro-to-macro bridge.** A heterogeneous-agent block maps paths of
aggregate inputs (prices, transfers) into paths of aggregate outputs
(consumption, assets) through millions of individual decisions. To first
order it is summarized by its **Jacobian** `J_{t,s}`: the response of the
date-`t` aggregate to a date-`s` shock announced at date `0`. ABRS show the
whole `T × T` Jacobian follows from a few objects computed once, via the
**fake-news matrix** `F`. This is what makes heterogeneous-agent GE
(`Bridges/Equilibrium/PartialGeneral`, `Macro/IKC`) computable.

**Setting** (`Block`). A finite set `Z` of individual states with
steady-state distribution `D`, steady-state transition matrix `Λ` (row `z`
gives the distribution of tomorrow's state) and individual outcome `y`
(e.g. consumption). **Assumption (time invariance):** around the steady state
the household problem is time-invariant, so the first-order effect at date
`t` of a shock at date `s` depends only on the **horizon** `s − t` and
vanishes once the shock has passed (`t > s`). This is built into the data:
`dy u` and `dΛ u` are the first-order responses of the outcome and of the
transition matrix to a shock `u` periods ahead (the policy chosen at `t`
governs the move from `t` to `t + 1`). The linearized responses of the
distribution and of the aggregate are then **defined** (`dD`, `J`) by
`dD_{t+1} = dD_t Λ + [t ≤ s] D dΛ_{s−t}`, `dD_0 = 0`,
`J_{t,s} = [t ≤ s] D · dy_{s−t} + dD_t · y`,
which is the first-order expansion of `D_{t+1} = D_t Λ_t`, `Y_t = D_t · y_t`.
All results below are exact identities about this linear recursion; nothing
here derives `dy`, `dΛ` from a Bellman equation or links `J` to the
derivative of a nonlinear model.

**Results.** With `𝒴_u = D · dy_u` (`curlyY`), `𝒟_u = D dΛ_u` (`curlyD`) and
the **expectation vectors** `𝒫_k = Λᵏ y` (`expVec`):
* `fake_news`: `J_{t+1,s+1} = J_{t,s} + F_{t+1,s+1}`, where the fake-news
  matrix is `F_{0,s} = 𝒴_s` and `F_{t+1,s} = 𝒟_s · 𝒫_t` (`fakeNews`).
* `J_zero_left`, `J_zero_right`: the first row and column equal `F`.
* `J_eq_sum`: hence `J_{t,s} = Σ_{k ≤ min(t,s)} F_{t−k, s−k}`: the full
  Jacobian is a cumulative sum of `F` along diagonals, which needs only one
  backward pass (`𝒴, 𝒟`) and one forward pass (`𝒫`).
* `curlyD_sum_zero`, `fakeNews_tendsto_zero`, `fakeNews_tendsto_zero_of_pow`:
  if perturbed transitions stay stochastic (rows of `dΛ_u` sum to zero) and
  the chain is ergodic (`Λᵏ → 𝟙 π`, hence `Λᵏ y → (π · y)𝟙`), then
  `F_{t,s} → 0` as `t → ∞` for each fixed `s`. (ABRS's sparsity argument also
  uses decay in `s` from discounting; that is not formalized.)
* `iid_fakeNews`, `iid_toeplitz`, `iid_first_column`: if all rows of `Λ`
  equal a distribution `π` (steady-state transitions are independent of
  today's state; the perturbation `dΛ` may depend on it), `F_{t,s} = 0` for
  `t ≥ 2`, so the Jacobian is Toeplitz from date `1` on,
  `J_{t+2,s+2} = J_{t+1,s+1}`, and `J_{t+2,0} = 0`. (If all states were
  exogenous and i.i.d., `dΛ = 0` and this would be trivial.)
* `example_nontoeplitz`: a concrete two-state block where `J_{1,1} = 3/2`
  but `J_{0,0} = 1`: the first row is genuinely different.

**Deviations.** The block is given in linearized form: `dy` and `dΛ` (the
first-order responses of policies and of the induced transition matrix by
horizon) are primitives rather than derived from a Bellman equation; the
backward iteration that produces them is not formalized; time invariance is
assumed through the horizon indexing. `D` and `Λ` need not be a distribution
and a stochastic matrix for the identities; the decay and i.i.d. results state
the structure they use. Finite state space
(a discretized distribution, as in ABRS's implementation). One scalar input
shock and one scalar outcome. Steady-state invariance `D Λ = D` is not needed
for the identities.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace Econ
namespace SSJ

open Matrix Finset Filter Topology

/-- A linearized heterogeneous-agent block. -/
structure Block (Z : Type*) [Fintype Z] where
  /-- steady-state distribution -/
  D : Z → ℝ
  /-- steady-state transition matrix -/
  Λ : Matrix Z Z ℝ
  /-- individual outcome -/
  y : Z → ℝ
  /-- response of the outcome to a shock `u` periods ahead -/
  dy : ℕ → Z → ℝ
  /-- response of the transition matrix to a shock `u` periods ahead -/
  dΛ : ℕ → Matrix Z Z ℝ

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (B : Block Z)

namespace Block

/-- Response of the distribution at date `t` to a shock at date `s`. -/
def dD (s : ℕ) : ℕ → Z → ℝ
  | 0 => 0
  | t + 1 => dD s t ᵥ* B.Λ + if t ≤ s then B.D ᵥ* B.dΛ (s - t) else 0

/-- **The Jacobian**: response of the aggregate at date `t` to a shock at `s`. -/
def J (t s : ℕ) : ℝ := (if t ≤ s then B.dy (s - t) ⬝ᵥ B.D else 0) + B.dD s t ⬝ᵥ B.y

/-- `𝒴_u`: direct effect on the aggregate of news `u` periods ahead. -/
def curlyY (u : ℕ) : ℝ := B.dy u ⬝ᵥ B.D

/-- `𝒟_u`: effect on next period's distribution of news `u` periods ahead. -/
def curlyD (u : ℕ) : Z → ℝ := B.D ᵥ* B.dΛ u

/-- `𝒫_k = Λᵏ y`: expected outcome `k` periods ahead, by current state. -/
def expVec (k : ℕ) : Z → ℝ := (B.Λ ^ k) *ᵥ B.y

/-- **The fake-news matrix.** -/
def fakeNews : ℕ → ℕ → ℝ
  | 0, s => B.curlyY s
  | t + 1, s => B.curlyD s ⬝ᵥ B.expVec t

theorem dD_zero_shock (t : ℕ) : B.dD 0 (t + 1) = B.curlyD 0 ᵥ* (B.Λ ^ t) := by
  induction t with
  | zero => simp [dD, curlyD]
  | succ t ih =>
    rw [dD, ih, vecMul_vecMul, ← pow_succ]
    simp

theorem dD_succ_succ (s t : ℕ) :
    B.dD (s + 1) (t + 1) = B.dD s t + B.curlyD (s + 1) ᵥ* (B.Λ ^ t) := by
  induction t with
  | zero => simp [dD, curlyD]
  | succ t ih =>
    rw [dD, ih, add_vecMul, vecMul_vecMul, ← pow_succ]
    have e : s + 1 - (t + 1) = s - t := by omega
    by_cases h : t ≤ s
    · have h' : t + 1 ≤ s + 1 := by omega
      simp only [h', h, ite_true, e, dD]
      abel
    · have h' : ¬t + 1 ≤ s + 1 := by omega
      simp only [h', h, ite_false, dD]
      abel

/-- **The fake-news theorem** (ABRS Proposition 1): `J_{t+1,s+1} = J_{t,s} + F_{t+1,s+1}`. -/
theorem fake_news (t s : ℕ) : B.J (t + 1) (s + 1) = B.J t s + B.fakeNews (t + 1) (s + 1) := by
  simp only [J, fakeNews, expVec]
  rw [dD_succ_succ, add_dotProduct, ← dotProduct_mulVec]
  have e : s + 1 - (t + 1) = s - t := by omega
  by_cases h : t ≤ s
  · have h' : t + 1 ≤ s + 1 := by omega
    simp only [h', h, ite_true, e]; ring
  · have h' : ¬t + 1 ≤ s + 1 := by omega
    simp only [h', h, ite_false]; ring

/-- The first row of the Jacobian is the first row of `F`. -/
theorem J_zero_left (s : ℕ) : B.J 0 s = B.fakeNews 0 s := by
  simp [J, fakeNews, curlyY, dD]

/-- The first column of the Jacobian is the first column of `F`. -/
theorem J_zero_right (t : ℕ) : B.J (t + 1) 0 = B.fakeNews (t + 1) 0 := by
  simp only [J, fakeNews, expVec]
  have h' : ¬t + 1 ≤ 0 := by omega
  rw [dD_zero_shock, ← dotProduct_mulVec]
  simp only [h', ite_false, zero_add]

/-- **The Jacobian is the diagonal cumulative sum of the fake-news matrix.** -/
theorem J_eq_sum (t s : ℕ) :
    B.J t s = ∑ k ∈ range (min t s + 1), B.fakeNews (t - k) (s - k) := by
  induction t generalizing s with
  | zero => simp [J_zero_left]
  | succ t ih =>
    cases s with
    | zero => simp [J_zero_right]
    | succ s =>
      rw [fake_news, ih s, Nat.succ_min_succ, Finset.sum_range_succ' _ (min t s + 1)]
      simp only [Nat.sub_zero, Nat.add_sub_add_right]

omit [DecidableEq Z] in
/-- Perturbed transitions remain stochastic, so `𝒟_u` sums to zero. -/
theorem curlyD_sum_zero {u : ℕ} (h : ∀ z, ∑ z', B.dΛ u z z' = 0) : ∑ z, B.curlyD u z = 0 := by
  simp only [curlyD, vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

/-- **Fake news fades out** under ergodicity: if `Λᵏ y → c·𝟙` and the
perturbed transitions remain stochastic, `F_{t,s} → 0` as `t → ∞`. -/
theorem fakeNews_tendsto_zero {c : ℝ} (hP : Tendsto B.expVec atTop (𝓝 fun _ => c)) {s : ℕ}
    (h : ∀ z, ∑ z', B.dΛ s z z' = 0) :
    Tendsto (fun t => B.fakeNews (t + 1) s) atTop (𝓝 0) := by
  have hcont : Continuous fun v : Z → ℝ => B.curlyD s ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  have := (hcont.tendsto _).comp hP
  have hlim : B.curlyD s ⬝ᵥ (fun _ => c) = 0 := by
    simp only [dotProduct, ← Finset.sum_mul, B.curlyD_sum_zero h, zero_mul]
  rw [hlim] at this
  exact this

/-- **Fake news fades out for an ergodic chain**: if `Λᵏ` converges to the
rank-one matrix with every row `π`, and perturbed transitions remain
stochastic, then `F_{t,s} → 0` as `t → ∞`. -/
theorem fakeNews_tendsto_zero_of_pow {π : Z → ℝ}
    (hpow : Tendsto (fun k => B.Λ ^ k) atTop (𝓝 (Matrix.of fun _ z' => π z'))) {s : ℕ}
    (h : ∀ z, ∑ z', B.dΛ s z z' = 0) :
    Tendsto (fun t => B.fakeNews (t + 1) s) atTop (𝓝 0) := by
  refine B.fakeNews_tendsto_zero (c := π ⬝ᵥ B.y) ?_ h
  have hcont : Continuous fun A : Matrix Z Z ℝ => A *ᵥ B.y :=
    Continuous.matrix_mulVec continuous_id continuous_const
  have := (hcont.tendsto _).comp hpow
  have e : (Matrix.of fun _ z' => π z' : Matrix Z Z ℝ) *ᵥ B.y = fun _ => π ⬝ᵥ B.y := by
    funext z; simp [mulVec, dotProduct]
  rw [e] at this
  exact this

/-- **i.i.d. idiosyncratic states**: if every row of `Λ` is the same
distribution `π`, fake news beyond date `1` is zero. -/
theorem iid_fakeNews {π : Z → ℝ} (hπ : ∑ z, π z = 1) (hΛ : ∀ z z', B.Λ z z' = π z')
    {s : ℕ} (h : ∀ z, ∑ z', B.dΛ s z z' = 0) (t : ℕ) : B.fakeNews (t + 2) s = 0 := by
  have hpow : ∀ k, B.Λ ^ (k + 1) = B.Λ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext z z'
      simp only [Matrix.mul_apply, hΛ]
      rw [← Finset.sum_mul, hπ, one_mul]
  have hconst : B.expVec (t + 1) = fun _ => π ⬝ᵥ B.y := by
    funext z
    simp only [expVec, hpow, mulVec, dotProduct, hΛ]
  simp only [fakeNews, hconst, dotProduct, ← Finset.sum_mul, B.curlyD_sum_zero h, zero_mul]

/-- **With i.i.d. states the Jacobian is Toeplitz from date 1 on.** -/
theorem iid_toeplitz {π : Z → ℝ} (hπ : ∑ z, π z = 1) (hΛ : ∀ z z', B.Λ z z' = π z')
    (h : ∀ u z, ∑ z', B.dΛ u z z' = 0) (t s : ℕ) : B.J (t + 2) (s + 2) = B.J (t + 1) (s + 1) := by
  rw [fake_news, B.iid_fakeNews hπ hΛ (h _) t, add_zero]

/-- With i.i.d. states, a shock at date `0` has no effect from date `2` on. -/
theorem iid_first_column {π : Z → ℝ} (hπ : ∑ z, π z = 1) (hΛ : ∀ z z', B.Λ z z' = π z')
    (h : ∀ z, ∑ z', B.dΛ 0 z z' = 0) (t : ℕ) : B.J (t + 2) 0 = 0 := by
  rw [J_zero_right, B.iid_fakeNews hπ hΛ h t]

end Block

/-- A two-state block: i.i.d. states with probability `1/2`, outcome
`y = (0, 1)`, a direct unit effect of contemporaneous news, and news one
period ahead shifting next period's state from `0` towards `1`. -/
def exampleBlock : Block (Fin 2) :=
  { D := ![1 / 2, 1 / 2], Λ := fun _ _ => 1 / 2, y := ![0, 1],
    dy := fun u => if u = 0 then ![1, 1] else 0,
    dΛ := fun u => if u = 1 then !![-1, 1; 0, 0] else 0 }

/-- **Non-vacuity**: in `exampleBlock` the Jacobian is Toeplitz from date 1
(`iid_toeplitz` applies), yet `J_{0,0} = 1` while `J_{1,1} = J_{2,2} = 3/2`. -/
theorem example_nontoeplitz :
    exampleBlock.J 0 0 = 1 ∧ exampleBlock.J 1 1 = 3 / 2 ∧ exampleBlock.J 2 2 = 3 / 2 := by
  have h00 : exampleBlock.J 0 0 = 1 := by
    rw [Block.J_zero_left]
    simp [Block.fakeNews, Block.curlyY, exampleBlock, dotProduct, Fin.sum_univ_two]
    norm_num
  have h11 : exampleBlock.J 1 1 = 3 / 2 := by
    rw [Block.fake_news, h00]
    show 1 + exampleBlock.curlyD 1 ⬝ᵥ exampleBlock.expVec 0 = 3 / 2
    rw [show exampleBlock.expVec 0 = exampleBlock.y by simp [Block.expVec]]
    simp [Block.curlyD, exampleBlock, vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨h00, h11, ?_⟩
  rw [exampleBlock.iid_toeplitz (π := fun _ => 1 / 2) (by norm_num [Fin.sum_univ_two])
    (fun _ _ => rfl) (fun u z => ?_) 0 0, h11]
  by_cases hu : u = 1
  · subst hu; fin_cases z <;> simp [exampleBlock, Fin.sum_univ_two]
  · simp [exampleBlock, hu]

end SSJ
end Econ
