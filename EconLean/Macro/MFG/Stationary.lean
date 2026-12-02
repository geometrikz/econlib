/-
# Stationary equilibria of discounted mean field games

Jovanovic–Rosenthal (1988), "Anonymous sequential games", J. Math. Econ. 17;
Adlakha–Johari–Weintraub (2015), "Equilibria of dynamic games with many
players: existence, approximation, and market structure", JET 156;
Light–Weintraub (2022), "Mean field equilibrium: uniqueness, existence, and
comparative statics", Oper. Res. 70; Puterman, *Markov Decision Processes*,
§6.2 (discounted finite MDPs).

The finite-horizon files `MFG/LasryLions`, `MFG/Existence`, `MFG/Bellman` fix
a horizon `T`. Stationary models instead have an infinite horizon, discounting,
and a **stationary** population distribution (the reduced-form analogue of
the stationary equilibria of Bewley, Aiyagari and Hopenhayn models, where
the population interacts through prices and, in Hopenhayn, entry and exit).
This file proves existence of such equilibria on finite state and action
spaces.

**The game** (`Game`). States `X` and actions `A` are finite, `A` nonempty.
An agent in state `x` who takes action `a` moves to `y` with probability
`P x a y` and earns the flow payoff `r m x a`, which depends on the population
distribution `m` (continuously; continuity is required on all of `X → ℝ`,
which loses nothing, since a payoff continuous on the simplex extends
continuously by Tietze); payoffs are discounted at `β ∈ [0, 1)`.

**Individual problem** against a fixed distribution `m`.
* `V m` is the value function: the unique fixed point of the Bellman operator
  `(T_m v)(x) = max_a [r m x a + β Σ_y P x a y v y]` (`bellOp`, a
  `β`-contraction in the sup norm); `Q m x a` is the action value.
* `polVal m α` is the value of a stationary randomized policy `α`
  (`α x a` = probability of `a` in state `x`).
* `polVal_greedy`: a policy that only uses actions maximizing `Q m x ·`
  attains `V m` at every state; `polVal_le_V`: no stationary randomized policy
  does better at any state.
* `dist_V_le`, `continuous_V`: `‖V m - V m'‖ ≤ Σ_{x,a} |r m x a - r m' x a| / (1 - β)`,
  so `V` (and `Q`) depend continuously on `m`.

**Equilibrium** (`IsStationaryMFE α m`): `m` is a distribution, `α` a
stationary randomized policy, `m` is invariant under the state dynamics
induced by `α`, and `α` is optimal against `m` at **every** state among
stationary randomized policies (`polVal m α' x ≤ polVal m α x`).

**Results.**
* `exists_stationaryEq` (Jovanovic–Rosenthal): a fixed point of the
  correspondence on state–action distributions
  `ρ ↦ {ρ' invariant, supported on Q_{marg ρ}-maximizing actions}` exists, by
  Kakutani. The correspondence has convex values (linear constraints plus a
  support restriction), nonempty values (a greedy deterministic policy and an
  invariant distribution of its finite Markov chain, `exists_invariant`), and
  a closed graph (continuity of `Q` in `m`).
* `isStationaryMFE_of_eq`, `exists_stationaryMFE`: such a fixed point gives a
  stationary mean field equilibrium (dividing by the state marginal; at
  states of zero mass, a greedy action).
* `exampleGame`, `example_exists`: a two-location congestion game with a
  moving cost satisfies the hypotheses; `example_isStationaryMFE`: there the
  uniform distribution with everyone staying put is an equilibrium (value
  `-5` everywhere, `example_V`; moving costs `1/4` and gains nothing,
  `example_Q`).

**Scope.** Optimality is among stationary randomized Markov policies
(against a stationary `m`, history-dependent policies do no better in a
finite discounted MDP, Puterman Thm 6.2.10; not formalized). Transition
probabilities do not depend on `m`, and payoffs depend on the population
only through its state marginal `m`, not through the joint state–action
distribution as in Jovanovic–Rosenthal. No uniqueness or convergence claim; the
`N`-player approximation (`MFG/NPlayer`) is for the finite-horizon game.
-/
module

public import EconLean.Foundations.FixedPoint.Kakutani.Convex
public import EconLean.Macro.DP.MarkovChain
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace Econ
namespace StatMFG

open Finset Filter Topology Function

/-- A **stationary discounted mean field game** on finite states `X` and
actions `A`. -/
structure Game (X A : Type*) [Fintype X] [Fintype A] where
  β : ℝ
  β_nonneg : 0 ≤ β
  β_lt_one : β < 1
  P : X → A → X → ℝ
  P_nonneg : ∀ x a y, 0 ≤ P x a y
  P_sum : ∀ x a, ∑ y, P x a y = 1
  r : (X → ℝ) → X → A → ℝ
  r_cont : ∀ x a, Continuous fun m => r m x a

section Generic

variable {X A : Type*} [Fintype X] [Fintype A]

/-- A **stationary randomized policy**: each row is a probability vector over actions. -/
def IsPolicy (α : X → A → ℝ) : Prop := ∀ x, (∀ a, 0 ≤ α x a) ∧ ∑ a, α x a = 1

/-- The state marginal of a state–action distribution. -/
def marg (ρ : X × A → ℝ) (x : X) : ℝ := ∑ a, ρ (x, a)

/-- State–action distributions. -/
def SA (X A : Type*) [Fintype X] [Fintype A] : Set (X × A → ℝ) :=
  {ρ | (∀ p, 0 ≤ ρ p) ∧ ∑ p, ρ p = 1}

theorem sum_SA (ρ : X × A → ℝ) : ∑ p, ρ p = ∑ x, marg ρ x := by
  rw [← univ_product_univ, sum_product]; rfl

theorem convex_SA : Convex ℝ (SA X A) := by
  intro ρ hρ σ hσ s t hs ht hst
  refine ⟨fun p => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hρ.1 p)) (mul_nonneg ht (hσ.1 p))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hρ.2,
      hσ.2, hst, mul_one]

theorem isClosed_SA : IsClosed (SA X A) := by
  have h1 : IsClosed {ρ : X × A → ℝ | ∀ p, 0 ≤ ρ p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  have h2 : IsClosed {ρ : X × A → ℝ | ∑ p, ρ p = 1} :=
    isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
  exact h1.inter h2

theorem isCompact_SA : IsCompact (SA X A) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_SA ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun ρ hρ => ?_⟩
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ.1 p), ← hρ.2]
  exact single_le_sum (fun q _ => hρ.1 q) (mem_univ p)

omit [Fintype X] in
theorem continuous_marg (x : X) : Continuous fun ρ : X × A → ℝ => marg ρ x :=
  continuous_finsetSum _ fun a _ => continuous_apply (x, a)

theorem marg_nonneg {ρ : X × A → ℝ} (hρ : ρ ∈ SA X A) (x : X) : 0 ≤ marg ρ x :=
  sum_nonneg fun _ _ => hρ.1 _

theorem eq_zero_of_marg_eq_zero {ρ : X × A → ℝ} (hρ : ρ ∈ SA X A) {x : X}
    (h : marg ρ x = 0) (a : A) : ρ (x, a) = 0 :=
  (sum_eq_zero_iff_of_nonneg fun a _ => hρ.1 (x, a)).mp h a (mem_univ a)

omit [Fintype X] in
/-- Bounds on a finite maximum. -/
theorem abs_sup'_sub_le [Nonempty A] {f h : A → ℝ} {c : ℝ} (hc : ∀ a, |f a - h a| ≤ c) :
    |univ.sup' univ_nonempty f - univ.sup' univ_nonempty h| ≤ c := by
  rw [abs_le]
  constructor
  · have : univ.sup' univ_nonempty h ≤ univ.sup' univ_nonempty f + c := by
      refine sup'_le _ _ fun a _ => ?_
      have := (abs_le.mp (hc a)).1
      have h2 := le_sup' f (mem_univ a)
      linarith
    linarith
  · have : univ.sup' univ_nonempty f ≤ univ.sup' univ_nonempty h + c := by
      refine sup'_le _ _ fun a _ => ?_
      have := (abs_le.mp (hc a)).2
      have h2 := le_sup' h (mem_univ a)
      linarith
    linarith

end Generic

namespace Game

variable {X A : Type*} [Fintype X] [Fintype A] [Nonempty A] (g : Game X A)

omit [Nonempty A] in
/-- Averaging against a probability row moves a vector by at most its sup norm. -/
theorem abs_sum_P_le (x : X) (a : A) (v : X → ℝ) : |∑ y, g.P x a y * v y| ≤ ‖v‖ := by
  calc |∑ y, g.P x a y * v y| ≤ ∑ y, |g.P x a y * v y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, g.P x a y * ‖v‖ := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (g.P_nonneg x a y)]
        gcongr
        · exact g.P_nonneg x a y
        · exact (Real.norm_eq_abs (v y)).symm ▸ norm_le_pi_norm v y
    _ = ‖v‖ := by rw [← sum_mul, g.P_sum, one_mul]

/-- The action value against `m` and continuation `v`. -/
def qOf (m : X → ℝ) (v : X → ℝ) (x : X) (a : A) : ℝ := g.r m x a + g.β * ∑ y, g.P x a y * v y

/-- The **Bellman operator** against the distribution `m`. -/
def bellOp (m : X → ℝ) (v : X → ℝ) : X → ℝ := fun x => univ.sup' univ_nonempty (g.qOf m v x)

omit [Nonempty A] in
theorem abs_qOf_sub_le (m : X → ℝ) (v w : X → ℝ) (x : X) (a : A) :
    |g.qOf m v x a - g.qOf m w x a| ≤ g.β * ‖v - w‖ := by
  have e : g.qOf m v x a - g.qOf m w x a = g.β * ∑ y, g.P x a y * (v - w) y := by
    simp only [qOf, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring
  rw [e, abs_mul, abs_of_nonneg g.β_nonneg]
  gcongr
  · exact g.β_nonneg
  · exact g.abs_sum_P_le x a _

theorem norm_bellOp_sub_le (m : X → ℝ) (v w : X → ℝ) :
    ‖g.bellOp m v - g.bellOp m w‖ ≤ g.β * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg g.β_nonneg (norm_nonneg _))).2 fun x => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  exact abs_sup'_sub_le fun a => g.abs_qOf_sub_le m v w x a

theorem contracting (m : X → ℝ) : ContractingWith ⟨g.β, g.β_nonneg⟩ (g.bellOp m) := by
  refine ⟨by exact_mod_cast g.β_lt_one, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact g.norm_bellOp_sub_le m v w

/-- The **value function** against `m`. -/
def V (m : X → ℝ) : X → ℝ := ContractingWith.fixedPoint (g.bellOp m) (g.contracting m)

/-- The **action value** against `m`. -/
def Q (m : X → ℝ) (x : X) (a : A) : ℝ := g.qOf m (g.V m) x a

theorem bellOp_V (m : X → ℝ) : g.bellOp m (g.V m) = g.V m :=
  (g.contracting m).fixedPoint_isFixedPt

/-- **Bellman equation**: `V m x = max_a Q m x a`. -/
theorem V_eq_sup (m : X → ℝ) (x : X) : g.V m x = univ.sup' univ_nonempty (g.Q m x) := by
  conv_lhs => rw [← g.bellOp_V m]
  rfl

/-- Size of the payoff change between two distributions. -/
def rGap (m m' : X → ℝ) : ℝ := ∑ x, ∑ a, |g.r m x a - g.r m' x a|

omit [Nonempty A] in
theorem abs_r_sub_le_rGap (m m' : X → ℝ) (x : X) (a : A) :
    |g.r m x a - g.r m' x a| ≤ g.rGap m m' := by
  unfold rGap
  calc |g.r m x a - g.r m' x a| ≤ ∑ a', |g.r m x a' - g.r m' x a'| :=
        single_le_sum (f := fun a' => |g.r m x a' - g.r m' x a'|)
          (fun _ _ => abs_nonneg _) (mem_univ a)
    _ ≤ ∑ x', ∑ a', |g.r m x' a' - g.r m' x' a'| :=
        single_le_sum (f := fun x' => ∑ a', |g.r m x' a' - g.r m' x' a'|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)

/-- **Lipschitz dependence of the value on the payoffs**:
`‖V m - V m'‖ ≤ Σ_{x,a} |r m x a - r m' x a| / (1 - β)`. -/
theorem dist_V_le (m m' : X → ℝ) : dist (g.V m) (g.V m') ≤ g.rGap m m' / (1 - g.β) := by
  have h := (g.contracting m).dist_fixedPoint_fixedPoint_of_dist_le' (g.bellOp m')
    (g.contracting m).fixedPoint_isFixedPt (g.contracting m').fixedPoint_isFixedPt
    (C := g.rGap m m') (fun v => by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        abs_nonneg _)).2 fun x => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply]
      refine abs_sup'_sub_le fun a => ?_
      have : g.qOf m v x a - g.qOf m' v x a = g.r m x a - g.r m' x a := by
        simp only [qOf]; ring
      rw [this]
      exact g.abs_r_sub_le_rGap m m' x a)
  exact h

omit [Nonempty A] in
theorem continuous_rGap (m : X → ℝ) : Continuous fun m' => g.rGap m m' :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
    (continuous_const.sub (g.r_cont x a)).abs

omit [Nonempty A] in
theorem rGap_self (m : X → ℝ) : g.rGap m m = 0 := by simp [rGap]

/-- The value function is **continuous** in the population distribution. -/
theorem continuous_V : Continuous g.V := by
  rw [continuous_iff_continuousAt]
  intro m
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun m' => g.rGap m m' / (1 - g.β)) (𝓝 m) (𝓝 0) := by
    have := ((g.continuous_rGap m).tendsto m).div_const (1 - g.β)
    rwa [g.rGap_self, zero_div] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun m' => ?_) h1
  rw [dist_comm]
  exact g.dist_V_le m m'

theorem continuous_Q (x : X) (a : A) : Continuous fun m => g.Q m x a := by
  unfold Q qOf
  have hV : ∀ y, Continuous fun m => g.V m y := fun y => (continuous_apply y).comp g.continuous_V
  have := g.r_cont x a
  fun_prop

/-! ### Stationary randomized policies -/

/-- The policy-evaluation operator. -/
def polOp (m : X → ℝ) (α : X → A → ℝ) (v : X → ℝ) : X → ℝ :=
  fun x => ∑ a, α x a * g.qOf m v x a

omit [Nonempty A] in
theorem norm_polOp_sub_le (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) (v w : X → ℝ) :
    ‖g.polOp m α v - g.polOp m α w‖ ≤ g.β * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg g.β_nonneg (norm_nonneg _))).2 fun x => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, polOp, polOp, ← sum_sub_distrib]
  calc |∑ a, (α x a * g.qOf m v x a - α x a * g.qOf m w x a)|
      ≤ ∑ a, |α x a * g.qOf m v x a - α x a * g.qOf m w x a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, α x a * (g.β * ‖v - w‖) := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ((hα x).1 a)]
        gcongr
        · exact (hα x).1 a
        · exact g.abs_qOf_sub_le m v w x a
    _ = g.β * ‖v - w‖ := by rw [← sum_mul, (hα x).2, one_mul]

omit [Nonempty A] in
theorem polContracting (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) :
    ContractingWith ⟨g.β, g.β_nonneg⟩ (g.polOp m α) := by
  refine ⟨by exact_mod_cast g.β_lt_one, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact g.norm_polOp_sub_le m hα v w

open Classical in
/-- The **value of a stationary randomized policy** `α` against `m` (the
fixed point of policy evaluation; `0` if `α` is not a policy). -/
def polVal (m : X → ℝ) (α : X → A → ℝ) : X → ℝ :=
  if hα : IsPolicy α then ContractingWith.fixedPoint (g.polOp m α) (g.polContracting m hα)
  else 0

omit [Nonempty A] in
theorem polOp_polVal (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) :
    g.polOp m α (g.polVal m α) = g.polVal m α := by
  simp only [polVal, hα, ↓reduceDIte]
  exact (g.polContracting m hα).fixedPoint_isFixedPt

/-- `α` only uses actions that maximize `Q m x ·`. -/
def IsGreedy (m : X → ℝ) (α : X → A → ℝ) : Prop :=
  ∀ x a, 0 < α x a → ∀ a', g.Q m x a' ≤ g.Q m x a

/-- **Greedy policies are optimal**: a policy supported on maximizers of
`Q m x ·` has value `V m` at every state. -/
theorem polVal_greedy (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) (hg : g.IsGreedy m α) :
    g.polVal m α = g.V m := by
  have hfix : g.polOp m α (g.V m) = g.V m := by
    funext x
    rw [polOp, g.V_eq_sup m x]
    have : ∀ a, α x a * g.qOf m (g.V m) x a = α x a * univ.sup' univ_nonempty (g.Q m x) := by
      intro a
      rcases ((hα x).1 a).lt_or_eq with h | h
      · congr 1
        refine le_antisymm (le_sup' (g.Q m x) (mem_univ a)) (sup'_le _ _ fun a' _ => ?_)
        exact hg x a h a'
      · rw [← h, zero_mul, zero_mul]
    rw [sum_congr rfl fun a _ => this a, ← sum_mul, (hα x).2, one_mul]
  have h1 := (g.polContracting m hα).fixedPoint_unique (x := g.V m) hfix
  simp only [polVal, hα, ↓reduceDIte]
  exact h1.symm

theorem bellOp_mono (m : X → ℝ) {v w : X → ℝ} (h : v ≤ w) : g.bellOp m v ≤ g.bellOp m w := by
  intro x
  refine sup'_le _ _ fun a _ => (le_trans ?_ (le_sup' _ (mem_univ a)))
  unfold qOf
  gcongr with y
  · exact g.β_nonneg
  · exact g.P_nonneg x a y
  · exact h y

theorem polOp_le_bellOp (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) (v : X → ℝ) :
    g.polOp m α v ≤ g.bellOp m v := by
  intro x
  calc g.polOp m α v x = ∑ a, α x a * g.qOf m v x a := rfl
    _ ≤ ∑ a, α x a * univ.sup' univ_nonempty (g.qOf m v x) := by
        refine sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a)) ((hα x).1 a)
    _ = g.bellOp m v x := by rw [← sum_mul, (hα x).2, one_mul]; rfl

/-- **No stationary randomized policy beats the value function** at any state. -/
theorem polVal_le_V (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) : g.polVal m α ≤ g.V m := by
  have hJ : g.polVal m α ≤ g.bellOp m (g.polVal m α) := by
    calc g.polVal m α = g.polOp m α (g.polVal m α) := (g.polOp_polVal m hα).symm
      _ ≤ g.bellOp m (g.polVal m α) := g.polOp_le_bellOp m hα _
  have hiter : ∀ n, g.polVal m α ≤ (g.bellOp m)^[n] (g.polVal m α) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hJ.trans (g.bellOp_mono m ih)
  have ht := (g.contracting m).tendsto_iterate_fixedPoint (g.polVal m α)
  exact ge_of_tendsto ht (Eventually.of_forall hiter)

/-! ### Stationary equilibrium -/

/-- **Stationary mean field equilibrium**: `m` is a distribution, `α` a
stationary randomized policy, `m` is invariant under the dynamics induced by
`α`, and `α` is optimal against `m` at every state among stationary
randomized policies. -/
def IsStationaryMFE (α : X → A → ℝ) (m : X → ℝ) : Prop :=
  m ∈ Distributions X ∧ IsPolicy α ∧
    (∀ y, ∑ x, m x * ∑ a, α x a * g.P x a y = m y) ∧
    ∀ α', IsPolicy α' → ∀ x, g.polVal m α' x ≤ g.polVal m α x

/-- The best-reply correspondence on state–action distributions: invariant
state–action distributions supported on `Q_{marg ρ}`-maximizing actions. -/
def bestSA (ρ : X × A → ℝ) : Set (X × A → ℝ) :=
  {ρ' | ρ' ∈ SA X A ∧ (∀ y, ∑ x, ∑ a, ρ' (x, a) * g.P x a y = marg ρ' y) ∧
    ∀ x a a', ρ' (x, a) * (g.Q (marg ρ) x a' - g.Q (marg ρ) x a) ≤ 0}

/-- A fixed point `ρ ∈ bestSA ρ` (Jovanovic–Rosenthal's distributional equilibrium). -/
def IsStationaryEq (ρ : X × A → ℝ) : Prop := ρ ∈ g.bestSA ρ

theorem convex_bestSA (ρ : X × A → ℝ) : Convex ℝ (g.bestSA ρ) := by
  intro σ hσ τ hτ s t hs ht hst
  refine ⟨convex_SA hσ.1 hτ.1 hs ht hst, fun y => ?_, fun x a a' => ?_⟩
  · have h1 := hσ.2.1 y
    have h2 := hτ.2.1 y
    simp only [marg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum] at h1 h2 ⊢
    rw [h1, h2]
  · have h1 := hσ.2.2 x a a'
    have h2 := hτ.2.2 x a a'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨hs, h1⟩), mul_nonpos_iff.mpr (Or.inl ⟨ht, h2⟩)]

theorem isClosed_graph_bestSA :
    IsClosed {p : (X × A → ℝ) × (X × A → ℝ) | p.1 ∈ SA X A ∧ p.2 ∈ g.bestSA p.1} := by
  have hQ : ∀ x a, Continuous fun ρ : X × A → ℝ => g.Q (marg ρ) x a := fun x a =>
    (g.continuous_Q x a).comp (continuous_pi fun x => continuous_marg x)
  show IsClosed ({p : (X × A → ℝ) × (X × A → ℝ) | p.1 ∈ SA X A} ∩
    ({p | p.2 ∈ SA X A} ∩
      ({p | ∀ y, ∑ x, ∑ a, p.2 (x, a) * g.P x a y = marg p.2 y} ∩
        {p | ∀ x a a', p.2 (x, a) * (g.Q (marg p.1) x a' - g.Q (marg p.1) x a) ≤ 0})))
  refine (isClosed_SA.preimage continuous_fst).inter
    ((isClosed_SA.preimage continuous_snd).inter (IsClosed.inter ?_ ?_))
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
        ((continuous_apply (x, a)).comp continuous_snd).mul continuous_const
    · exact (continuous_marg y).comp continuous_snd
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun a => isClosed_iInter fun a' =>
      isClosed_le ?_ continuous_const
    exact ((continuous_apply (x, a)).comp continuous_snd).mul
      (((hQ x a').comp continuous_fst).sub ((hQ x a).comp continuous_fst))

/-- A greedy action at each state. -/
def greedyAct (m : X → ℝ) (x : X) : A :=
  Classical.choose (exists_max_image univ (g.Q m x) univ_nonempty)

theorem greedyAct_spec (m : X → ℝ) (x : X) (a' : A) : g.Q m x a' ≤ g.Q m x (g.greedyAct m x) :=
  (Classical.choose_spec (exists_max_image univ (g.Q m x) univ_nonempty)).2 a' (mem_univ a')

theorem bestSA_nonempty [Nonempty X] [DecidableEq A] (ρ : X × A → ℝ) :
    (g.bestSA ρ).Nonempty := by
  set d := g.greedyAct (marg ρ)
  let M : Matrix X X ℝ := fun x y => g.P x (d x) y
  have hM : IsStochastic M := ⟨fun x y => g.P_nonneg _ _ _, fun x => g.P_sum _ _⟩
  obtain ⟨π, hπ, hinv⟩ := exists_invariant hM
  refine ⟨fun p => if p.2 = d p.1 then π p.1 else 0, ⟨⟨fun p => ?_, ?_⟩, fun y => ?_,
    fun x a a' => ?_⟩⟩
  · dsimp only; split_ifs; exacts [hπ.1 _, le_rfl]
  · rw [sum_SA]; simp only [marg, sum_ite_eq', mem_univ, ↓reduceIte]; exact hπ.2
  · simp only [marg, sum_ite_eq', mem_univ, ↓reduceIte, ite_mul, zero_mul]
    have := congrFun hinv y
    rw [Matrix.vecMul, dotProduct] at this
    simpa [M] using this
  · dsimp only
    split_ifs with h
    · subst h
      have := g.greedyAct_spec (marg ρ) x a'
      nlinarith [hπ.1 x]
    · simp

/-- **Existence of a distributional stationary equilibrium** (Kakutani). -/
theorem exists_stationaryEq [Nonempty X] : ∃ ρ, IsStationaryEq g ρ := by
  classical
  have hne : (SA X A).Nonempty := by
    obtain ⟨ρ, hρ⟩ := g.bestSA_nonempty 0
    exact ⟨ρ, hρ.1⟩
  obtain ⟨ρ, -, hρ⟩ := Kakutani.exists_fixedPoint convex_SA isCompact_SA hne
    (φ := g.bestSA) (fun _ _ _ h => h.1) (fun ρ _ => g.bestSA_nonempty ρ)
    (fun ρ _ => g.convex_bestSA ρ) g.isClosed_graph_bestSA
  exact ⟨ρ, hρ⟩

/-- The policy read off a state–action distribution: `ρ(x, ·)/marg ρ x` where
the state has mass, a greedy action elsewhere. -/
def polOf [DecidableEq A] (ρ : X × A → ℝ) (x : X) (a : A) : ℝ :=
  if 0 < marg ρ x then ρ (x, a) / marg ρ x
  else if a = g.greedyAct (marg ρ) x then 1 else 0

theorem marg_mul_polOf [DecidableEq A] {ρ : X × A → ℝ} (hρ : ρ ∈ SA X A) (x : X) (a : A) :
    marg ρ x * g.polOf ρ x a = ρ (x, a) := by
  unfold polOf
  split_ifs with h
  · field_simp
  · have h0 : marg ρ x = 0 := le_antisymm (not_lt.mp h) (marg_nonneg hρ x)
    rw [h0, zero_mul, eq_zero_of_marg_eq_zero hρ h0]
  · have h0 : marg ρ x = 0 := le_antisymm (not_lt.mp h) (marg_nonneg hρ x)
    rw [h0, zero_mul, eq_zero_of_marg_eq_zero hρ h0]

theorem isPolicy_polOf [DecidableEq A] {ρ : X × A → ℝ} (hρ : ρ ∈ SA X A) :
    IsPolicy (g.polOf ρ) := by
  intro x
  by_cases h : 0 < marg ρ x
  · simp only [polOf, h, ↓reduceIte]
    refine ⟨fun a => div_nonneg (hρ.1 _) h.le, ?_⟩
    rw [← sum_div]; exact div_self h.ne'
  · simp only [polOf, h, ↓reduceIte]
    refine ⟨fun a => by split_ifs <;> norm_num, ?_⟩
    simp

theorem isGreedy_polOf [DecidableEq A] {ρ : X × A → ℝ} (hρ : IsStationaryEq g ρ) :
    g.IsGreedy (marg ρ) (g.polOf ρ) := by
  intro x a ha a'
  unfold polOf at ha
  split_ifs at ha with h h'
  · have hpos : 0 < ρ (x, a) := by
      by_contra hn
      have : ρ (x, a) / marg ρ x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) h.le
      linarith
    have := hρ.2.2 x a a'
    by_contra hc
    have : 0 < ρ (x, a) * (g.Q (marg ρ) x a' - g.Q (marg ρ) x a) :=
      mul_pos hpos (by linarith [not_le.mp hc])
    linarith
  · subst h'; exact g.greedyAct_spec _ x a'
  · norm_num at ha

/-- **A distributional equilibrium gives a stationary mean field equilibrium.** -/
theorem isStationaryMFE_of_eq [DecidableEq A] {ρ : X × A → ℝ} (hρ : IsStationaryEq g ρ) :
    g.IsStationaryMFE (g.polOf ρ) (marg ρ) := by
  have hSA := hρ.1
  refine ⟨⟨marg_nonneg hSA, by rw [← sum_SA]; exact hSA.2⟩, g.isPolicy_polOf hSA,
    fun y => ?_, fun α' hα' x => ?_⟩
  · rw [← hρ.2.1 y]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, g.marg_mul_polOf hSA]
  · rw [g.polVal_greedy _ (g.isPolicy_polOf hSA) (g.isGreedy_polOf hρ)]
    exact g.polVal_le_V _ hα' x

/-- **Existence of a stationary mean field equilibrium.** -/
theorem exists_stationaryMFE [Nonempty X] : ∃ α m, g.IsStationaryMFE α m := by
  classical
  obtain ⟨ρ, hρ⟩ := g.exists_stationaryEq
  exact ⟨_, _, g.isStationaryMFE_of_eq hρ⟩

end Game

end StatMFG

/-! ### Example -/

namespace StatMFG

/-- A **two-location congestion game**: the action is the destination, the
flow payoff is minus the population share at the destination minus a moving
cost `1/4` when moving, and `β = 9/10`. -/
def exampleGame : Game (Fin 2) (Fin 2) where
  β := 9 / 10
  β_nonneg := by norm_num
  β_lt_one := by norm_num
  P x a y := if y = a then 1 else 0
  P_nonneg x a y := by split_ifs <;> norm_num
  P_sum x a := by simp
  r m x a := -m a - if a = x then 0 else 1 / 4
  r_cont x a := by fun_prop

theorem example_exists : ∃ α m, exampleGame.IsStationaryMFE α m :=
  exampleGame.exists_stationaryMFE

/-- Everyone stays put. -/
def stay (x a : Fin 2) : ℝ := if a = x then 1 else 0

/-- The uniform distribution. -/
def half (_ : Fin 2) : ℝ := 1 / 2

theorem example_V : exampleGame.V half = fun _ => -5 := by
  have hfix : exampleGame.bellOp half (fun _ => -5) = fun _ => -5 := by
    funext x
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ => ?_
      simp only [Game.qOf, exampleGame, half]
      fin_cases x <;> fin_cases a <;> simp <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ x))
      simp only [Game.qOf, exampleGame, half]
      fin_cases x <;> simp <;> norm_num
  exact ((exampleGame.contracting half).fixedPoint_unique hfix).symm

theorem example_Q (x a : Fin 2) :
    exampleGame.Q half x a = -5 - if a = x then 0 else 1 / 4 := by
  simp only [Game.Q, Game.qOf, example_V]
  simp only [exampleGame, half, Fin.sum_univ_two]
  fin_cases x <;> fin_cases a <;> norm_num

/-- **An explicit equilibrium.** In the example, the uniform distribution
with everyone staying put is a stationary mean field equilibrium (moving
costs `1/4` and gains nothing). -/
theorem example_isStationaryMFE : exampleGame.IsStationaryMFE stay half := by
  have hpol : IsPolicy stay := fun x => ⟨fun a => by unfold stay; split_ifs <;> norm_num,
    by fin_cases x <;> simp [stay]⟩
  refine ⟨⟨fun _ => by norm_num [half], by simp [half]⟩, hpol,
    fun y => ?_, fun α' hα' x => ?_⟩
  · fin_cases y <;> simp [stay, half, exampleGame]
  · have hg : exampleGame.IsGreedy half stay := by
      intro x a ha a'
      have hax : a = x := by
        by_contra h; simp [stay, h] at ha
      rw [example_Q, example_Q, hax]
      simp only [↓reduceIte]
      split_ifs <;> norm_num
    rw [exampleGame.polVal_greedy half hpol hg]
    exact exampleGame.polVal_le_V half hα' x

end StatMFG
end Econ
