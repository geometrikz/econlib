/-
# Mean field equilibria are approximate equilibria of large finite games

Model: Gomes–Mohr–Souza, "Discrete time, finite state space mean field
games", J. Math. Pures Appl. 93 (2010). Approximation result in the spirit of
Huang–Malhamé–Caines (2006) and Carmona–Delarue, *Probabilistic Theory of Mean
Field Games* II (2018), ch. 6.
PLAN.md §7.2, bridge B2 (finite agents → continuum).

Macro models posit a continuum of agents; real economies have finitely many.
This file proves the basic bridge for the finite-state, finite-horizon mean
field games of `MFG/LasryLions`: a mean field equilibrium, used by every one of
`N` players, is an `ε_N`-Nash equilibrium of the `N`-player game, with
`ε_N = 2 (T + 1) K / √(N - 1) → 0`.

**The `N`-player game.** Players `P` (a finite type, `N = |P|`) start i.i.d.
from `m₀`; player `k` follows a Markov policy `pol k`, independently of the
others, so the law of the state profile at each date is the product of the
individual flows (`profLaw`, which evolves by the independent transition
kernel, `profLaw_succ`). Player `i` pays the control cost `L`, the congestion
cost `F t (emp_{-i}) (x_i)` and the terminal cost `G (emp_{-i}) (x_i)`, where
`emp_{-i}` is the **empirical distribution of the other players' states**
(`costN`). `IsEpsNash` asks that no player gain more than `ε` by switching to
any admissible Markov policy.

**Results.**
* `iidMean_emp_sq`, `iidMean_sqDist_le`: a weak law of large numbers,
  `E (emp x - m x)² = m x (1 - m x)/n` for each state, so
  `E Σₓ (emp x - m x)² ≤ 1/n` for `n` i.i.d. draws.
* `abs_iidMean_sub_le`: for `K`-Lipschitz `F`, `|E F(emp) - F(m)| ≤ K / √n`.
* `costN_eq_costAgainst`: when the others play `α`, player `i` faces a
  single-agent problem against the expected costs `E F(emp_{-i})`.
* `isEpsNash_of_isEquilibrium`: the bridge theorem; `tendsto_epsNash_bound`:
  the error vanishes as `N → ∞`.

**Scope.** Lipschitz continuity (Euclidean norm, on distributions) gives the
explicit rate. The Euclidean norm is stronger than the usual `ℓ¹`/total
variation: an `ℓ¹`-Lipschitz `F` with constant `K'` is Euclidean-Lipschitz with
`K = K' √|X|`, so the bound is not dimension-free in that sense. With a single
player (`N = 1`) the "others" are empty and `costN` evaluates `F` at a junk
(zero) distribution; the theorems assume `N ≥ 2`. Mere continuity gives
`ε_N → 0` without a rate (`Macro/MFG/NPlayerCont`). Deviations are restricted to Markov policies of the player's own
state; deviations conditioning on the other players' states are not covered.
Only the symmetric profile `α` is treated. The converse direction (limits
of symmetric `N`-player equilibria are mean field equilibria) is in
`Macro/MFG/NPlayerLimit`.
-/
module

public import EconLean.Macro.MFG.Bellman

@[expose] public section

namespace Econ

namespace MFG

open Finset

/-! ### Empirical distributions of i.i.d. draws -/

section IID

variable {X : Type*} [Fintype X] [DecidableEq X] {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The **empirical distribution** of the states `z : Q → X` of a finite
population `Q`. -/
noncomputable def emp (z : Q → X) : X → ℝ :=
  fun x => ((univ.filter fun j => z j = x).card : ℝ) / Fintype.card Q

/-- Expectation of `h` when the population's states are i.i.d. with law `m`. -/
noncomputable def iidMean (m : X → ℝ) (h : (Q → X) → ℝ) : ℝ :=
  ∑ z : Q → X, (∏ j, m (z j)) * h z

omit [DecidableEq X] in
theorem iidMean_prod (m : X → ℝ) (f : Q → X → ℝ) :
    iidMean m (fun z => ∏ j, f j (z j)) = ∏ j, ∑ x, m x * f j x := by
  unfold iidMean
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun z _ => by rw [← prod_mul_distrib]

omit [DecidableEq X] in
theorem iidMean_one {m : X → ℝ} (hm : IsDist m) : iidMean (Q := Q) m (fun _ => 1) = 1 := by
  have := iidMean_prod (Q := Q) m (fun _ _ => 1)
  simp only [prod_const_one, mul_one, hm.2] at this
  exact this

omit [DecidableEq X] in
theorem iidMean_add (m : X → ℝ) (h₁ h₂ : (Q → X) → ℝ) :
    iidMean m (fun z => h₁ z + h₂ z) = iidMean m h₁ + iidMean m h₂ := by
  unfold iidMean; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
theorem iidMean_mul_const (m : X → ℝ) (c : ℝ) (h : (Q → X) → ℝ) :
    iidMean m (fun z => c * h z) = c * iidMean m h := by
  unfold iidMean; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
theorem iidMean_sum {ι : Type*} (s : Finset ι) (m : X → ℝ) (h : ι → (Q → X) → ℝ) :
    iidMean m (fun z => ∑ k ∈ s, h k z) = ∑ k ∈ s, iidMean m (h k) := by
  unfold iidMean; simp only [mul_sum]; rw [sum_comm]

omit [DecidableEq X] in
theorem iidMean_mono {m : X → ℝ} (hm : IsDist m) {h₁ h₂ : (Q → X) → ℝ}
    (h : ∀ z, h₁ z ≤ h₂ z) : iidMean m h₁ ≤ iidMean m h₂ :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (prod_nonneg fun _ _ => hm.1 _)

/-- One coordinate is distributed as `m`. -/
theorem iidMean_ind {m : X → ℝ} (hm : IsDist m) (j : Q) (x : X) :
    iidMean m (fun z => if z j = x then (1 : ℝ) else 0) = m x := by
  have := iidMean_prod (Q := Q) m (fun l y => if l = j then (if y = x then 1 else 0) else 1)
  have e : (fun z : Q → X => ∏ l, (if l = j then (if z l = x then (1 : ℝ) else 0) else 1)) =
      fun z => if z j = x then 1 else 0 := by
    funext z; rw [prod_ite_eq' univ j (fun l => if z l = x then (1 : ℝ) else 0)]; simp
  rw [e] at this
  rw [this]
  have e2 : ∀ l, ∑ y, m y * (if l = j then (if y = x then (1 : ℝ) else 0) else 1) =
      if l = j then m x else 1 := fun l => by
    split_ifs
    · simp
    · simp [hm.2]
  simp only [e2]
  rw [prod_ite_eq' univ j (fun _ => m x)]
  simp

/-- Two distinct coordinates are independent. -/
theorem iidMean_ind_ind {m : X → ℝ} (hm : IsDist m) {j k : Q} (hjk : j ≠ k) (x : X) :
    iidMean m (fun z => (if z j = x then (1 : ℝ) else 0) * (if z k = x then 1 else 0)) =
      m x * m x := by
  have := iidMean_prod (Q := Q) m (fun l y =>
    (if l = j then (if y = x then 1 else 0) else 1) * (if l = k then (if y = x then 1 else 0) else 1))
  have e : (fun z : Q → X => ∏ l, ((if l = j then (if z l = x then (1 : ℝ) else 0) else 1) *
      (if l = k then (if z l = x then (1 : ℝ) else 0) else 1))) =
      fun z => (if z j = x then (1 : ℝ) else 0) * (if z k = x then 1 else 0) := by
    funext z
    rw [prod_mul_distrib, prod_ite_eq' univ j (fun l => if z l = x then (1 : ℝ) else 0),
      prod_ite_eq' univ k (fun l => if z l = x then (1 : ℝ) else 0)]
    simp
  rw [e] at this
  rw [this]
  have e2 : ∀ l, ∑ y, m y * ((if l = j then (if y = x then (1 : ℝ) else 0) else 1) *
      (if l = k then (if y = x then (1 : ℝ) else 0) else 1)) =
      (if l = j then m x else 1) * (if l = k then m x else 1) := fun l => by
    by_cases h1 : l = j
    · subst h1; simp [hjk]
    · by_cases h2 : l = k
      · subst h2; simp [h1]
      · simp [h1, h2, hm.2]
  simp only [e2]
  rw [prod_mul_distrib, prod_ite_eq' univ j (fun _ => m x), prod_ite_eq' univ k (fun _ => m x)]
  simp

omit [DecidableEq X] in
theorem iidMean_sub (m : X → ℝ) (h₁ h₂ : (Q → X) → ℝ) :
    iidMean m (fun z => h₁ z - h₂ z) = iidMean m h₁ - iidMean m h₂ := by
  unfold iidMean; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
theorem iidMean_congr (m : X → ℝ) {h₁ h₂ : (Q → X) → ℝ} (h : ∀ z, h₁ z = h₂ z) :
    iidMean m h₁ = iidMean m h₂ := by
  unfold iidMean; exact sum_congr rfl fun z _ => by rw [h z]

/-- Covariances of the centred indicators. -/
theorem iidMean_cov {m : X → ℝ} (hm : IsDist m) (j k : Q) (x : X) :
    iidMean m (fun z => ((if z j = x then (1 : ℝ) else 0) - m x) *
      ((if z k = x then (1 : ℝ) else 0) - m x)) = if j = k then m x - m x ^ 2 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left (rfl : j = j)]
    have e : ∀ z : Q → X, ((if z j = x then (1 : ℝ) else 0) - m x) *
        ((if z j = x then (1 : ℝ) else 0) - m x) =
        (1 - 2 * m x) * (if z j = x then (1 : ℝ) else 0) + m x ^ 2 * 1 := fun z => by
      split_ifs <;> ring
    rw [iidMean_congr m e, iidMean_add, iidMean_mul_const, iidMean_mul_const, iidMean_ind hm,
      iidMean_one hm]
    ring
  · rw [ite_eq_right hjk]
    have e : ∀ z : Q → X, ((if z j = x then (1 : ℝ) else 0) - m x) *
        ((if z k = x then (1 : ℝ) else 0) - m x) =
        ((if z j = x then (1 : ℝ) else 0) * (if z k = x then 1 else 0) -
          m x * (if z j = x then (1 : ℝ) else 0)) -
          (m x * (if z k = x then (1 : ℝ) else 0) - m x ^ 2 * 1) := fun z => by ring
    rw [iidMean_congr m e, iidMean_sub, iidMean_sub, iidMean_sub, iidMean_mul_const,
      iidMean_mul_const, iidMean_mul_const, iidMean_ind_ind hm hjk, iidMean_ind hm,
      iidMean_ind hm, iidMean_one hm]
    ring

/-- **The variance of an empirical frequency**: `E (emp x - m x)² = m x (1 - m x) / n`. -/
theorem iidMean_emp_sq {m : X → ℝ} (hm : IsDist m) (hQ : 0 < Fintype.card Q) (x : X) :
    iidMean m (fun z : Q → X => (emp z x - m x) ^ 2) = (m x - m x ^ 2) / Fintype.card Q := by
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  have hrep : ∀ z : Q → X, (emp z x - m x) ^ 2 = (1 / (Fintype.card Q : ℝ)) ^ 2 *
      ∑ j, ∑ k, ((if z j = x then (1 : ℝ) else 0) - m x) *
        ((if z k = x then (1 : ℝ) else 0) - m x) := fun z => by
    have hs : ∑ j, ((if z j = x then (1 : ℝ) else 0) - m x) =
        ((univ.filter fun j => z j = x).card : ℝ) - Fintype.card Q * m x := by
      rw [sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
    rw [← sum_mul_sum, ← sq, hs]
    unfold emp
    field_simp
  rw [iidMean_congr m hrep, iidMean_mul_const, iidMean_sum]
  simp_rw [iidMean_sum, iidMean_cov hm, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Weak law of large numbers for empirical distributions**:
`E Σₓ (emp x - m x)² ≤ 1 / n`. -/
theorem iidMean_sqDist_le {m : X → ℝ} (hm : IsDist m) (hQ : 0 < Fintype.card Q) :
    iidMean m (fun z : Q → X => ∑ x, (emp z x - m x) ^ 2) ≤ 1 / Fintype.card Q := by
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  rw [iidMean_sum]
  simp_rw [iidMean_emp_sq hm hQ]
  rw [← sum_div, sum_sub_distrib, hm.2]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith [sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (m x)]

omit [DecidableEq Q] in
/-- Empirical distributions are distributions. -/
theorem emp_isDist (z : Q → X) (hQ : 0 < Fintype.card Q) : IsDist (emp z) := by
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  refine ⟨fun x => by unfold emp; positivity, ?_⟩
  unfold emp
  rw [← sum_div, div_eq_one_iff_eq hn.ne']
  have := card_eq_sum_card_fiberwise (f := z) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ] at this
  exact_mod_cast this.symm

omit [DecidableEq X] in
/-- Jensen's inequality for the square root, for i.i.d. means. -/
theorem iidMean_sqrt_le {m : X → ℝ} (hm : IsDist m) (S : (Q → X) → ℝ) (hS : ∀ z, 0 ≤ S z) :
    iidMean m (fun z => Real.sqrt (S z)) ≤ Real.sqrt (iidMean m S) := by
  set w : (Q → X) → ℝ := fun z => ∏ j, m (z j)
  have hw : ∀ z, 0 ≤ w z := fun z => prod_nonneg fun _ _ => hm.1 _
  have hw1 : ∑ z, w z = 1 := by
    have := iidMean_one (Q := Q) hm; unfold iidMean at this; simpa using this
  have h0 : 0 ≤ iidMean m (fun z => Real.sqrt (S z)) :=
    sum_nonneg fun z _ => mul_nonneg (hw z) (Real.sqrt_nonneg _)
  rw [Real.le_sqrt h0 (show 0 ≤ iidMean m S from
    sum_nonneg fun z _ => mul_nonneg (hw z) (hS z))]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (w z))
    (fun z => Real.sqrt (w z) * Real.sqrt (S z))
  have e1 : ∀ z, Real.sqrt (w z) * (Real.sqrt (w z) * Real.sqrt (S z)) = w z * Real.sqrt (S z) :=
    fun z => by rw [← mul_assoc, Real.mul_self_sqrt (hw z)]
  have e2 : ∀ z, Real.sqrt (w z) ^ 2 = w z := fun z => Real.sq_sqrt (hw z)
  have e3 : ∀ z, (Real.sqrt (w z) * Real.sqrt (S z)) ^ 2 = w z * S z := fun z => by
    rw [mul_pow, Real.sq_sqrt (hw z), Real.sq_sqrt (hS z)]
  simp only [e1, e2, e3, hw1, one_mul] at cs
  exact cs

/-- **Mean-field approximation of the expected interaction cost.** If `F` is
`K`-Lipschitz (Euclidean norm) at `m` on distributions, the expected cost
`E F(emp z)` under `n` i.i.d. draws from `m` is within `K / √n` of `F m`. -/
theorem abs_iidMean_sub_le {m : X → ℝ} (hm : IsDist m) (hQ : 0 < Fintype.card Q)
    {F : (X → ℝ) → X → ℝ} {K : ℝ} (hK : 0 ≤ K) (x : X)
    (hF : ∀ μ, IsDist μ → |F μ x - F m x| ≤ K * Real.sqrt (∑ y, (μ y - m y) ^ 2)) :
    |iidMean m (fun z : Q → X => F (emp z) x) - F m x| ≤ K / Real.sqrt (Fintype.card Q) := by
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  have e : iidMean m (fun z : Q → X => F (emp z) x) - F m x =
      iidMean m (fun z : Q → X => F (emp z) x - F m x) := by
    rw [iidMean_sub]
    have := iidMean_mul_const (Q := Q) m (F m x) (fun _ => 1)
    rw [iidMean_one hm, mul_one] at this
    rw [this]
  rw [e]
  have habs : |iidMean m (fun z : Q → X => F (emp z) x - F m x)| ≤
      iidMean m (fun z : Q → X => |F (emp z) x - F m x|) := by
    unfold iidMean
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => hm.1 _)]
  refine habs.trans ((iidMean_mono hm fun z => hF _ (emp_isDist z hQ)).trans ?_)
  rw [iidMean_mul_const]
  have hj := iidMean_sqrt_le hm (fun z : Q → X => ∑ y, (emp z y - m y) ^ 2)
    fun z => sum_nonneg fun y _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hj hK).trans ?_
  rw [div_eq_mul_inv, ← Real.sqrt_inv]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK
  rw [← one_div]
  exact iidMean_sqDist_le hm hQ

end IID

/-! ### The `N`-player game -/

namespace Game

variable {X : Type*} [Fintype X] [DecidableEq X] (g : Game X)
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **Law of the state profile** at date `t` when each player `k` follows the
Markov policy `pol k` and players' transitions are independent: the product of
the individual flows. (`profLaw_succ` checks that it evolves as the Markov
chain on profiles with independent transitions.) -/
noncomputable def profLaw (pol : P → Policy X) (t : ℕ) (y : P → X) : ℝ :=
  ∏ k, g.flow (pol k) t (y k)

omit [DecidableEq X] [DecidableEq P] in
theorem profLaw_zero (pol : P → Policy X) (y : P → X) :
    g.profLaw pol 0 y = ∏ k, g.m₀ (y k) := rfl

omit [DecidableEq X] in
/-- The profile law follows the product (independent) transition kernel. -/
theorem profLaw_succ (pol : P → Policy X) (t : ℕ) (y : P → X) :
    g.profLaw pol (t + 1) y = ∑ y' : P → X, g.profLaw pol t y' * ∏ k, pol k t (y' k) (y k) := by
  unfold profLaw
  show ∏ k, ∑ x, g.flow (pol k) t x * pol k t x (y k) = _
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y' _ => by rw [← prod_mul_distrib]

/-- **Expected total cost of player `i`** in the `N`-player game in which each
player `k` follows `pol k`: control costs, plus congestion costs
`F t (emp_{-i}) (x_i)` and terminal cost `G (emp_{-i}) (x_i)`, where
`emp_{-i}` is the empirical distribution of the *other* players' states. -/
noncomputable def costN (pol : P → Policy X) (i : P) : ℝ :=
  ∑ t ∈ range g.T, ∑ y : P → X, g.profLaw pol t y *
      (g.L t (y i) (pol i t (y i)) + g.F t (emp fun j : {j // j ≠ i} => y j) (y i)) +
    ∑ y : P → X, g.profLaw pol g.T y * g.G (emp fun j : {j // j ≠ i} => y j) (y i)

/-- **`ε`-Nash equilibrium** of the `N`-player game: no player gains more than
`ε` by deviating to any admissible Markov policy *of her own state*
(decentralised information; deviations conditioning on the others' states are
not considered). -/
def IsEpsNash (pol : P → Policy X) (ε : ℝ) : Prop :=
  ∀ i (β : Policy X), β.Admissible → g.costN pol i ≤ g.costN (Function.update pol i β) i + ε

/-- Cost of a single agent following `β` against given flow costs `Fe t x`
(dates `t < T`) and terminal costs `Ge x`. -/
noncomputable def costAgainst (β : Policy X) (Fe : ℕ → X → ℝ) (Ge : X → ℝ) : ℝ :=
  ∑ t ∈ range g.T, ∑ x, g.flow β t x * (g.L t x (β t x) + Fe t x) + ∑ x, g.flow β g.T x * Ge x

omit [DecidableEq X] in
theorem cost_eq_costAgainst (β : Policy X) (m : ℕ → X → ℝ) :
    g.cost β m = g.costAgainst β (fun t x => g.F t (m t) x) (fun x => g.G (m g.T) x) := by
  unfold cost controlCost envCost costAgainst
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

omit [DecidableEq X] in
/-- Costs against nearby environments are close. -/
theorem abs_costAgainst_sub_le {β : Policy X} (hβ : β.Admissible) {Fe Fe' : ℕ → X → ℝ}
    {Ge Ge' : X → ℝ} {δ : ℝ} (hF : ∀ t < g.T, ∀ x, |Fe t x - Fe' t x| ≤ δ)
    (hG : ∀ x, |Ge x - Ge' x| ≤ δ) :
    |g.costAgainst β Fe Ge - g.costAgainst β Fe' Ge'| ≤ (g.T + 1) * δ := by
  have hw : ∀ t (d : X → ℝ), (∀ x, |d x| ≤ δ) → |∑ x, g.flow β t x * d x| ≤ δ := fun t d hd => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |g.flow β t x * d x| ≤ ∑ x, g.flow β t x * δ := sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg ((g.flow_isDist hβ t).1 x)]
          exact mul_le_mul_of_nonneg_left (hd x) ((g.flow_isDist hβ t).1 x)
      _ = δ := by rw [← sum_mul, (g.flow_isDist hβ t).2, one_mul]
  have e : g.costAgainst β Fe Ge - g.costAgainst β Fe' Ge' =
      ∑ t ∈ range g.T, ∑ x, g.flow β t x * (Fe t x - Fe' t x) +
        ∑ x, g.flow β g.T x * (Ge x - Ge' x) := by
    unfold costAgainst
    rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun t _ => by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun x _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ t ∈ range g.T, ∑ x, g.flow β t x * (Fe t x - Fe' t x)| ≤ g.T * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ t ∈ range g.T, δ :=
          sum_le_sum fun t ht => hw t _ fun x => hF t (mem_range.1 ht) x
      _ = g.T * δ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h2 := hw g.T _ hG
  linarith

omit [DecidableEq X] in
/-- Splitting a profile into one player's state and the others' states. -/
theorem sum_profile_split (i : P) (w : P → X → ℝ) (H : X → ({j // j ≠ i} → X) → ℝ) :
    ∑ y : P → X, (∏ k, w k (y k)) * H (y i) (fun j => y j) =
      ∑ x, w i x * ∑ z : {j // j ≠ i} → X, (∏ j : {j // j ≠ i}, w j.1 (z j)) * H x z := by
  rw [← (Equiv.funSplitAt i X).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e1 : (Equiv.funSplitAt i X).symm (x, z) i = x := by simp [Equiv.funSplitAt]
  have e2 : (fun j : {j // j ≠ i} => (Equiv.funSplitAt i X).symm (x, z) j) = z := by
    funext j; simp [Equiv.funSplitAt, j.2]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, e1, e2]
  have e3 : ∏ j : {j // j ≠ i}, w j ((Equiv.funSplitAt i X).symm (x, z) j) =
      ∏ j : {j // j ≠ i}, w j.1 (z j) := by
    refine prod_congr rfl fun j _ => ?_
    rw [show (Equiv.funSplitAt i X).symm (x, z) j = z j from congrFun e2 j]
  rw [e3]; ring

/-- **Reduction to a single agent**: when every other player follows the
admissible policy `α`, player `i`'s cost is her single-agent cost against the
*expected* congestion and terminal costs under i.i.d. draws of the others'
states from the flow of `α`. -/
theorem costN_eq_costAgainst {α : Policy X} (hα : α.Admissible) {pol : P → Policy X} {i : P}
    (hothers : ∀ j, j ≠ i → pol j = α) :
    g.costN pol i = g.costAgainst (pol i)
      (fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X => g.F t (emp z) x)
      (fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x) := by
  have hw : ∀ t (j : {j // j ≠ i}), g.flow (pol j) t = g.flow α t := fun t j => by
    rw [hothers j j.2]
  unfold costN costAgainst profLaw
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [sum_profile_split i (fun k => g.flow (pol k) t)
      (fun x z => g.L t x (pol i t x) + g.F t (emp z) x)]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    simp only [hw]
    have := iidMean_add (Q := {j // j ≠ i}) (g.flow α t) (fun _ => g.L t x (pol i t x))
      (fun z => g.F t (emp z) x)
    unfold iidMean at this
    rw [this]
    congr 1
    have h1 := iidMean_mul_const (Q := {j // j ≠ i}) (g.flow α t) (g.L t x (pol i t x))
      (fun _ => 1)
    rw [iidMean_one (g.flow_isDist hα t), mul_one] at h1
    unfold iidMean at h1
    exact h1
  · rw [sum_profile_split i (fun k => g.flow (pol k) g.T) (fun x z => g.G (emp z) x)]
    refine sum_congr rfl fun x _ => ?_
    simp only [hw]
    rfl

theorem card_others (i : P) : (Fintype.card {j // j ≠ i} : ℝ) = Fintype.card P - 1 := by
  have h := Fintype.card_subtype_compl (fun j : P => j = i)
  simp only [Fintype.card_unique] at h
  have h1 : 1 ≤ Fintype.card P := Fintype.card_pos_iff.2 ⟨i⟩
  rw [show Fintype.card {j // j ≠ i} = Fintype.card {j // ¬ j = i} from rfl, h,
    Nat.cast_sub h1, Nat.cast_one]

/-- **Mean field equilibria are approximate Nash equilibria of large finite
games** (Gomes–Mohr–Souza 2010; Carmona–Delarue 2018, ch. 6). Let `(α, m)` be a
mean field equilibrium and let `F t` (`t < T`) and `G` be `K`-Lipschitz on
distributions (Euclidean norm on `X → ℝ`). In the game with a finite set `P`
of `N ≥ 2` players, each player's congestion and terminal costs depending on
the empirical distribution of the *others'* states, all players using `α` is an
`ε`-Nash equilibrium, against deviations to Markov policies of the player's
own state, with `ε = 2 (T + 1) K / √(N - 1)`. -/
theorem isEpsNash_of_isEquilibrium {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hP : 1 < Fintype.card P) :
    g.IsEpsNash (fun _ : P => α) (2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card P - 1)))) := by
  intro i β hβ
  have hn : 0 < Fintype.card {j // j ≠ i} := by
    have := card_others i
    have : (0 : ℝ) < Fintype.card {j // j ≠ i} := by
      rw [this]; have : (1 : ℝ) < Fintype.card P := by exact_mod_cast hP
      linarith
    exact_mod_cast this
  set δ := K / Real.sqrt (Fintype.card P - 1)
  have hδ : δ = K / Real.sqrt (Fintype.card {j // j ≠ i}) := by rw [card_others]
  set Fb : ℕ → X → ℝ := fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X =>
    g.F t (emp z) x
  set Gb : X → ℝ := fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x
  have hmd : ∀ t ≤ g.T, IsDist (m t) := fun t ht => by
    rw [h.consistent t ht]; exact g.flow_isDist h.admissible t
  have hFb : ∀ t < g.T, ∀ x, |Fb t x - g.F t (m t) x| ≤ δ := fun t ht x => by
    rw [hδ]
    show |iidMean (g.flow α t) (fun z : {j // j ≠ i} → X => g.F t (emp z) x) - _| ≤ _
    rw [← h.consistent t ht.le]
    exact abs_iidMean_sub_le (hmd t ht.le) hn hK x fun μ hμ => hFL t ht μ (m t) hμ (hmd t ht.le) x
  have hGb : ∀ x, |Gb x - g.G (m g.T) x| ≤ δ := fun x => by
    rw [hδ]
    show |iidMean (g.flow α g.T) (fun z : {j // j ≠ i} → X => g.G (emp z) x) - _| ≤ _
    rw [← h.consistent g.T le_rfl]
    exact abs_iidMean_sub_le (hmd g.T le_rfl) hn hK x
      fun μ hμ => hGL μ (m g.T) hμ (hmd g.T le_rfl) x
  have e1 : g.costN (fun _ : P => α) i = g.costAgainst α Fb Gb :=
    g.costN_eq_costAgainst h.admissible (fun _ _ => rfl)
  have e2 : g.costN (Function.update (fun _ : P => α) i β) i = g.costAgainst β Fb Gb := by
    rw [g.costN_eq_costAgainst h.admissible (fun j hj => Function.update_of_ne hj _ _),
      Function.update_self]
  have hopt := h.optimal β hβ
  rw [g.cost_eq_costAgainst, g.cost_eq_costAgainst] at hopt
  have d1 := g.abs_costAgainst_sub_le h.admissible hFb hGb
  have d2 := g.abs_costAgainst_sub_le hβ hFb hGb
  rw [e1, e2]
  rw [abs_le] at d1 d2
  linarith [d1.2, d2.1]

/-- The approximation error `2 (T + 1) K / √(N - 1)` vanishes as the number of
players `N` grows. -/
theorem tendsto_epsNash_bound (T : ℕ) (K : ℝ) :
    Filter.Tendsto (fun N : ℕ => 2 * ((T + 1) * (K / Real.sqrt ((N : ℝ) - 1))))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) - 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop |>.congr
        fun N => by ring)
  have h2 := (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := K)) h1)
  have := (h2.const_mul ((T : ℝ) + 1)).const_mul 2
  simpa using this

end Game

end MFG

end Econ
