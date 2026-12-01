/-
# Mean field games with forbidden transitions (infinite transition costs)

Gomes–Mohr–Souza, "Discrete time, finite state space mean field games",
J. Math. Pures Appl. 93 (2010) (switching costs that may be infinite);
Bertsekas, *Nonlinear Programming*, §5.4 (exact penalty functions).

`MFG/Existence` and `MFG/ExistenceWeak` assume real-valued control costs on the
whole probability simplex, so a move from `x` to `y` can never be ruled out.
In many applications some moves are impossible (one-way roads, irreversible
investment, a graph of feasible migrations): their cost is `+∞`. This file
covers that case.

**Objects.** An *allowed-transition relation* `A t x y` says that moving from
`x` to `y` at date `t` is possible. The admissible rows at `(t, x)` form the
face `face A t x` of the simplex: probability vectors putting no mass on
forbidden destinations. The control cost `L t x` is only required to be
continuous and convex **on this face**; its values elsewhere are irrelevant
(they stand for `+∞`). A policy `Respects A` if it never uses a forbidden
move before the horizon, and `IsConstrainedEquilibrium A α m` is a mean field
equilibrium in which both the equilibrium policy and its competitors are
restricted to such policies.

**Results.**
* `exists_constrained_equilibrium`: if every state has at least one allowed
  move at every date `t < T`, the costs `L t x` are continuous and convex on
  the faces, and `F t`, `G` are continuous on the simplex, a constrained mean
  field equilibrium exists, and its policy is moreover optimal among
  constrained policies for an individual starting at **any** date and state.
* `penalty_exact`: an **exact-penalty** result. Replace infinite costs by a
  finite charge `K` per unit of forbidden mass (and evaluate `L` after
  redirecting forbidden mass to a fixed allowed state, `penalize`). For `K`
  above a threshold that is independent of the path (it is built from bounds
  on `L`, `F`, `G`), every Bellman-optimal policy of the penalized game against any path
  of distributions respects the constraint.
* `penalty_exact_iff`: for such `K` the Bellman-optimal policies of the
  penalized game are exactly the constrained policies that are optimal among
  constrained policies from every date and state.
* `J_penalize`, `cost_penalize`: on constrained policies the penalized game
  and the original game have the same costs-to-go and population costs.
* `exists_unique_constrained_path`, `constrained_common_path`,
  `constrained_lasryLions`: Lasry–Lions
  uniqueness of the equilibrium path carries over to constrained equilibria.
* `isConstrainedEquilibrium_true_iff`, `face_true`: with nothing forbidden the
  notion is the mean field equilibrium of `IsEquilibrium`.
* `oneWay_constrained`: a one-way road where the constraint binds; no
  constrained equilibrium is an unconstrained one.

**Relation to literal `+∞` costs.** With an extended-real cost
`L̄ = L` on the face and `+∞` off it, and the convention `0 · ∞ = 0`, an
admissible policy has finite population cost iff it uses no forbidden move at
a *reached* state, and then its cost is `cost`. `Respects` also rules out
forbidden rows at unreached states. When every `(t, x)` with `t < T` has an
allowed move (the hypothesis of the existence theorem) this is harmless:
such rows never change the flow or the population cost, so any finite-cost
policy can be changed at unreached states into one that respects `A` with the
same flow and cost. Without that hypothesis the two notions differ: a state
that is never reached and has no allowed move does not matter in the `+∞`
model, but leaves no policy that respects `A`.

**Proof.** The penalized game has real, continuous, convex control costs on
the whole simplex (a continuous convex function composed with a linear map,
plus a linear penalty), so `exists_bellman_equilibrium_of_simplex` gives a
Bellman-optimal equilibrium of it. By `penalty_exact` its policy respects the
constraint: moving forbidden mass `f > 0` to the allowed state lowers the
control cost by `K f` and changes the continuation by at most `2 C f`, where
`C` bounds every cost-to-go. The costs of constrained policies are unchanged
by the penalty, so the equilibrium of the penalized game is a constrained
equilibrium of the original game.

**Scope.** As in `MFG/Existence`: finite states, finite horizon, Markov
policies, population equilibrium. The allowed sets may depend on date and
state. For the notion `IsConstrainedEquilibrium` the nonemptiness hypothesis is
necessary: a state with no allowed move at some date `t < T` admits no
constrained policy at all
(`not_respects_of_empty`, `not_exists_constrained_equilibrium`).
-/
module

public import EconLean.Macro.MFG.ExistenceWeak

@[expose] public section

namespace Econ

namespace MFG

open Finset Set Classical

variable {X : Type*} [Fintype X]

/-! ### Redirecting forbidden mass -/

/-- The **forbidden mass** of `p`: the total weight outside the allowed set `A`. -/
noncomputable def forbMass (A : X → Prop) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ y, if A y then 0 else p y
  map_add' p q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp

/-- **Redirect** the forbidden mass of `p` to the state `y₀`. -/
noncomputable def redirect (A : X → Prop) (y₀ : X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun p y := (if A y then p y else 0) + if y = y₀ then forbMass A p else 0
  map_add' p q := by
    funext y
    simp only [Pi.add_apply, map_add]
    split_ifs <;> ring
  map_smul' c p := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    split_ifs <;> ring

theorem forbMass_apply (A : X → Prop) (p : X → ℝ) :
    forbMass A p = ∑ y, if A y then 0 else p y := rfl

theorem redirect_apply (A : X → Prop) (y₀ : X) (p : X → ℝ) (y : X) :
    redirect A y₀ p y = (if A y then p y else 0) + if y = y₀ then forbMass A p else 0 := rfl

theorem forbMass_eq_zero {A : X → Prop} {p : X → ℝ} (hp : ∀ y, ¬ A y → p y = 0) :
    forbMass A p = 0 := by
  rw [forbMass_apply]
  exact sum_eq_zero fun y _ => by split_ifs with h <;> simp [hp y, h]

theorem forbMass_nonneg {A : X → Prop} {p : X → ℝ} (hp : ∀ y, 0 ≤ p y) : 0 ≤ forbMass A p :=
  sum_nonneg fun y _ => by split_ifs <;> simp [hp y]

theorem le_forbMass {A : X → Prop} {p : X → ℝ} (hp : ∀ y, 0 ≤ p y) {y : X} (hy : ¬ A y) :
    p y ≤ forbMass A p := by
  rw [forbMass_apply]
  have := single_le_sum (f := fun z => if A z then (0 : ℝ) else p z)
    (fun z _ => by split_ifs <;> simp [hp z]) (mem_univ y)
  simpa [hy] using this

/-- Redirecting leaves a row without forbidden mass unchanged. -/
theorem redirect_eq_self {A : X → Prop} (y₀ : X) {p : X → ℝ} (hp : ∀ y, ¬ A y → p y = 0) :
    redirect A y₀ p = p := by
  funext y
  rw [redirect_apply, forbMass_eq_zero hp]
  by_cases h : A y <;> simp [h, hp y]

theorem forbMass_redirect {A : X → Prop} {y₀ : X} (hy₀ : A y₀) (p : X → ℝ) :
    forbMass A (redirect A y₀ p) = 0 := by
  refine forbMass_eq_zero fun y hy => ?_
  have : y ≠ y₀ := fun e => hy (e ▸ hy₀)
  simp [redirect_apply, hy, this]

theorem sum_redirect_mul (A : X → Prop) (y₀ : X) (p W : X → ℝ) :
    ∑ y, redirect A y₀ p y * W y =
      ∑ y, (if A y then p y else 0) * W y + forbMass A p * W y₀ := by
  simp only [redirect_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq']
  simp

/-- **Redirecting is cheap in continuation value**: with a continuation bounded
by `C`, moving forbidden mass `f` to `y₀` changes the expected continuation by
at most `2 C f`. -/
theorem sum_redirect_mul_le {A : X → Prop} (y₀ : X) {p W : X → ℝ} (hp : ∀ y, 0 ≤ p y)
    {C : ℝ} (hW : ∀ y, |W y| ≤ C) :
    ∑ y, redirect A y₀ p y * W y ≤ ∑ y, p y * W y + 2 * C * forbMass A p := by
  rw [sum_redirect_mul]
  have hsplit : ∑ y, p y * W y =
      ∑ y, (if A y then p y else 0) * W y + ∑ y, (if A y then 0 else p y) * W y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> ring
  have h1 : forbMass A p * W y₀ ≤ forbMass A p * C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW y₀)) (forbMass_nonneg hp)
  have h2 : -(forbMass A p * C) ≤ ∑ y, (if A y then 0 else p y) * W y := by
    rw [forbMass_apply, sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun y _ => ?_
    split_ifs
    · simp
    · have := neg_abs_le (W y)
      nlinarith [hp y, hW y]
  linarith

/-- A uniform bound from finitely many bounds. -/
theorem exists_common_bound {ι : Type*} [Fintype ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i c c', c ≤ c' → P i c → P i c') (h : ∀ i, ∃ c, P i c) : ∃ c, ∀ i, P i c := by
  choose c hc using h
  exact ⟨∑ i, |c i|, fun i => hmono i _ _ ((le_abs_self _).trans
    (single_le_sum (fun j _ => abs_nonneg (c j)) (mem_univ i))) (hc i)⟩

/-! ### Constrained games -/

namespace Game

variable (g : Game X)

/-- The **face** of the simplex of rows at `(t, x)` that put no mass on
forbidden destinations. -/
def face (A : ℕ → X → X → Prop) (t : ℕ) (x : X) : Set (X → ℝ) :=
  {p | p ∈ g.distSet ∧ ∀ y, ¬ A t x y → p y = 0}

/-- A policy **respects** `A` if it never moves to a forbidden state before
the horizon. -/
def Respects (A : ℕ → X → X → Prop) (β : Policy X) : Prop :=
  ∀ t < g.T, ∀ x y, ¬ A t x y → β t x y = 0

/-- A **constrained mean field equilibrium**: the policy is admissible and
respects `A`, generates the path, and minimises the population's cost among
admissible policies that respect `A`. -/
structure IsConstrainedEquilibrium (A : ℕ → X → X → Prop) (α : Policy X)
    (m : ℕ → X → ℝ) : Prop where
  admissible : α.Admissible
  respects : g.Respects A α
  consistent : ∀ t ≤ g.T, m t = g.flow α t
  optimal : ∀ β : Policy X, β.Admissible → g.Respects A β → g.cost α m ≤ g.cost β m

/-- The **penalized game**: before the horizon the control cost of a row `p`
is `L` evaluated after redirecting the forbidden mass to `y₀ t x`, plus `K`
per unit of forbidden mass. -/
noncomputable def penalize (A : ℕ → X → X → Prop) (y₀ : ℕ → X → X) (K : ℝ) : Game X :=
  { g with
    L := fun t x => if t < g.T then
      fun p => g.L t x (redirect (A t x) (y₀ t x) p) + K * forbMass (A t x) p else 0 }

variable {g}

theorem isCompact_face (A : ℕ → X → X → Prop) (t : ℕ) (x : X) : IsCompact (g.face A t x) := by
  have hc : IsClosed {p : X → ℝ | ∀ y, ¬ A t x y → p y = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply y) continuous_const
  exact g.isCompact_distSet.inter_right hc

theorem face_subset (A : ℕ → X → X → Prop) (t : ℕ) (x : X) : g.face A t x ⊆ g.distSet :=
  fun _ hp => hp.1

theorem redirect_mem_face {A : ℕ → X → X → Prop} {t : ℕ} {x y₀ : X} (hy₀ : A t x y₀)
    {p : X → ℝ} (hp : p ∈ g.distSet) : redirect (A t x) y₀ p ∈ g.face A t x := by
  refine ⟨⟨fun y => ?_, ?_⟩, fun y hy => ?_⟩
  · rw [redirect_apply]
    have := forbMass_nonneg (A := A t x) hp.1
    have := hp.1 y
    split_ifs <;> linarith
  · rw [show (∑ y, redirect (A t x) y₀ p y) = ∑ y, redirect (A t x) y₀ p y * 1 by simp,
      sum_redirect_mul]
    simp only [mul_one]
    rw [forbMass_apply, ← sum_add_distrib, ← hp.2]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  · have : y ≠ y₀ := fun e => hy (e ▸ hy₀)
    simp [redirect_apply, hy, this]

theorem penalize_L {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {t : ℕ} (ht : t < g.T)
    (x : X) (p : X → ℝ) :
    (g.penalize A y₀ K).L t x p =
      g.L t x (redirect (A t x) (y₀ t x) p) + K * forbMass (A t x) p := by
  simp only [penalize, ite_eq_left ht]

/-- On rows without forbidden mass the penalized cost is the original cost. -/
theorem penalize_L_of_zero {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {t : ℕ}
    (ht : t < g.T) (x : X) {p : X → ℝ} (hp : ∀ y, ¬ A t x y → p y = 0) :
    (g.penalize A y₀ K).L t x p = g.L t x p := by
  rw [penalize_L ht, redirect_eq_self _ hp, forbMass_eq_zero hp, mul_zero, add_zero]

/-- Costs-to-go only depend on the rows from the current date on. -/
theorem J_congr {g h : Game X} (hT : g.T = h.T) (hF : g.F = h.F) (hG : g.G = h.G)
    {β β' : Policy X} (m : ℕ → X → ℝ) {t₀ : ℕ}
    (hrow : ∀ s, t₀ ≤ s → s < g.T → ∀ x, β s x = β' s x ∧ g.L s x (β s x) = h.L s x (β' s x)) :
    ∀ t, t₀ ≤ t → ∀ x, g.J β m t x = h.J β' m t x := by
  suffices ∀ n t, g.T - t = n → t₀ ≤ t → ∀ x, g.J β m t x = h.J β' m t x from
    fun t ht x => this _ t rfl ht x
  intro n
  induction n with
  | zero =>
    intro t ht _ x
    rw [g.J_of_ge β m (by omega), h.J_of_ge β' m (by omega), hT, hG]
  | succ n ih =>
    intro t ht ht₀ x
    have hlt : t < g.T := by omega
    rw [g.J_of_lt β m hlt, h.J_of_lt β' m (hT ▸ hlt), (hrow t ht₀ hlt x).2, (hrow t ht₀ hlt x).1,
      hF]
    congr 1
    exact sum_congr rfl fun y _ => by rw [ih (t + 1) (by omega) (by omega) y]

theorem flow_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} (β : Policy X)
    (t : ℕ) : (g.penalize A y₀ K).flow β t = g.flow β t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    show ∑ x, (g.penalize A y₀ K).flow β t x * β t x y = ∑ x, g.flow β t x * β t x y
    rw [ih]

/-- On constrained policies the penalized and original costs-to-go agree. -/
theorem J_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {β : Policy X}
    (hβ : g.Respects A β) (m : ℕ → X → ℝ) (t : ℕ) (x : X) :
    (g.penalize A y₀ K).J β m t x = g.J β m t x :=
  J_congr (g := g.penalize A y₀ K) (h := g) rfl rfl rfl m
    (fun s _ hs z => ⟨rfl, penalize_L_of_zero (g := g) hs z (hβ s hs z)⟩) t
    (Nat.zero_le _) x

/-- On constrained policies the penalized and original population costs agree. -/
theorem cost_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {β : Policy X}
    (hβ : g.Respects A β) (m : ℕ → X → ℝ) :
    (g.penalize A y₀ K).cost β m = g.cost β m := by
  rw [cost_eq_sum_J, cost_eq_sum_J]
  exact sum_congr rfl fun x _ => by rw [J_penalize hβ]; rfl

/-- The penalized control costs are continuous on the whole simplex. -/
theorem continuousOn_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X}
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x)) (K : ℝ) (t : ℕ) (x : X) :
    ContinuousOn ((g.penalize A y₀ K).L t x) g.distSet := by
  by_cases ht : t < g.T
  · have e : (g.penalize A y₀ K).L t x = fun p => g.L t x (redirect (A t x) (y₀ t x) p) +
        K * forbMass (A t x) p := funext fun p => penalize_L ht x p
    rw [e]
    refine ContinuousOn.add ?_ (continuous_const.mul
      (LinearMap.continuous_of_finiteDimensional _)).continuousOn
    exact (hLc t ht x).comp (LinearMap.continuous_of_finiteDimensional _).continuousOn
      fun p hp => redirect_mem_face (hy₀ t ht x) hp
  · have e : (g.penalize A y₀ K).L t x = fun _ => 0 := by
      simp only [penalize, ite_eq_right ht]; rfl
    rw [e]
    exact continuousOn_const

/-- The penalized control costs are convex on the whole simplex. -/
theorem convexOn_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X}
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x)) (K : ℝ) (t : ℕ)
    (ht : t < g.T) (x : X) : ConvexOn ℝ g.distSet ((g.penalize A y₀ K).L t x) := by
  have e : (g.penalize A y₀ K).L t x = fun p => g.L t x (redirect (A t x) (y₀ t x) p) +
      (K • forbMass (A t x)) p := funext fun p => by
    rw [penalize_L ht x p, LinearMap.smul_apply, smul_eq_mul]
  rw [e]
  refine ConvexOn.add ?_ (LinearMap.convexOn _ g.convex_distSet)
  exact ((hLconv t ht x).comp_linearMap _).subset
    (fun p hp => redirect_mem_face (hy₀ t ht x) hp) g.convex_distSet

/-! ### Bounds on the cost-to-go -/

theorem J_ge_of_bound (h : Game X) {β : Policy X} (hβ : β.Admissible) (m : ℕ → X → ℝ)
    {c d : ℝ} (hc : ∀ t < h.T, ∀ x, -c ≤ h.F t (m t) x + h.L t x (β t x))
    (hd : ∀ x, -d ≤ h.G (m h.T) x) :
    ∀ n t, h.T - t = n → ∀ x, -(n * c + d) ≤ h.J β m t x := by
  intro n
  induction n with
  | zero =>
    intro t ht x
    rw [h.J_of_ge β m (by omega)]
    simpa using hd x
  | succ n ih =>
    intro t ht x
    have hlt : t < h.T := by omega
    rw [h.J_of_lt β m hlt]
    have hs := sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) y) ((hβ t x).1 y)
    rw [← sum_mul, (hβ t x).2] at hs
    have := hc t hlt x
    push_cast
    linarith

theorem J_le_of_bound (h : Game X) {β : Policy X} (hβ : β.Admissible) (m : ℕ → X → ℝ)
    {c d : ℝ} (hc : ∀ t < h.T, ∀ x, h.F t (m t) x + h.L t x (β t x) ≤ c)
    (hd : ∀ x, h.G (m h.T) x ≤ d) :
    ∀ n t, h.T - t = n → ∀ x, h.J β m t x ≤ n * c + d := by
  intro n
  induction n with
  | zero =>
    intro t ht x
    rw [h.J_of_ge β m (by omega)]
    simpa using hd x
  | succ n ih =>
    intro t ht x
    have hlt : t < h.T := by omega
    rw [h.J_of_lt β m hlt]
    have hs := sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) y) ((hβ t x).1 y)
    rw [← sum_mul, (hβ t x).2] at hs
    have := hc t hlt x
    push_cast
    linarith

/-! ### Exact penalty -/

/-- **Exact penalty.** If `y₀ t x` is an allowed move at every `(t, x)` with
`t < T`, and `L` (on the faces), `F` and `G` (on the simplex) are continuous,
there is a threshold `K₀`, the same for every path of distributions, such
that for every penalty `K > K₀`, every Bellman-optimal policy of the
penalized game against any path of distributions respects the constraint. -/
theorem penalty_exact (A : ℕ → X → X → Prop) (y₀ : ℕ → X → X)
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ K₀, ∀ K > K₀, ∀ α m, (g.penalize A y₀ K).IsBellmanOptimal α m →
      (∀ t ≤ g.T, m t ∈ g.distSet) → g.Respects A α := by
  -- uniform bounds on `F`, `G` and `L`
  obtain ⟨cF, hcF⟩ := exists_common_bound
    (P := fun (i : Fin g.T) c => ∀ μ ∈ g.distSet, ∀ x, |g.F i μ x| ≤ c)
    (fun _ _ _ hcc h μ hμ x => (h μ hμ x).trans hcc) (fun i => by
      obtain ⟨C, hC⟩ := g.isCompact_distSet.exists_bound_of_continuousOn (hF i i.2)
      exact ⟨C, fun μ hμ x => by
        have := norm_le_pi_norm (g.F i μ) x
        rw [Real.norm_eq_abs] at this
        exact this.trans (hC μ hμ)⟩)
  obtain ⟨cL, hcL⟩ := exists_common_bound
    (P := fun (i : Fin g.T × X) c => ∀ p ∈ g.face A i.1 i.2, |g.L i.1 i.2 p| ≤ c)
    (fun _ _ _ hcc h p hp => (h p hp).trans hcc) (fun i => by
      obtain ⟨C, hC⟩ := (isCompact_face A i.1 i.2).exists_bound_of_continuousOn
        (hLc i.1 i.1.2 i.2)
      exact ⟨C, fun p hp => by have := hC p hp; rwa [Real.norm_eq_abs] at this⟩)
  obtain ⟨cG, hcG⟩ : ∃ c, ∀ μ ∈ g.distSet, ∀ x, |g.G μ x| ≤ c := by
    obtain ⟨C, hC⟩ := g.isCompact_distSet.exists_bound_of_continuousOn hG
    exact ⟨C, fun μ hμ x => by
      have := norm_le_pi_norm (g.G μ) x
      rw [Real.norm_eq_abs] at this
      exact this.trans (hC μ hμ)⟩
  have hF' : ∀ t < g.T, ∀ μ ∈ g.distSet, ∀ x, |g.F t μ x| ≤ |cF| :=
    fun t ht μ hμ x => (hcF ⟨t, ht⟩ μ hμ x).trans (le_abs_self _)
  have hL' : ∀ t < g.T, ∀ x, ∀ p ∈ g.face A t x, |g.L t x p| ≤ |cL| :=
    fun t ht x p hp => (hcL (⟨t, ht⟩, x) p hp).trans (le_abs_self _)
  have hG' : ∀ μ ∈ g.distSet, ∀ x, |g.G μ x| ≤ |cG| :=
    fun μ hμ x => (hcG μ hμ x).trans (le_abs_self _)
  set c := |cF| + |cL| with hc
  have hc0 : 0 ≤ c := by positivity
  set C := g.T * c + |cG| with hC
  refine ⟨2 * C, fun K hK α m hα hm => ?_⟩
  have hC0 : 0 ≤ C := by positivity
  have hK0 : 0 ≤ K := by linarith
  set g' := g.penalize A y₀ K
  -- the point-mass policy on the allowed moves `y₀`
  set γ : Policy X := fun s z w => if w = y₀ s z then 1 else 0
  have hγ : γ.Admissible := fun s z =>
    ⟨fun w => by simp only [γ]; split_ifs <;> norm_num, by simp [γ]⟩
  have hγA : g.Respects A γ := fun s hs z w hw => by
    have : w ≠ y₀ s z := fun e => hw (e ▸ hy₀ s hs z)
    simp [γ, this]
  -- every cost-to-go of `α` is bounded by `C`
  have hT' : g'.T = g.T := rfl
  have hWbd : ∀ t ≤ g.T, ∀ y, |g'.J α m t y| ≤ C := by
    intro t ht y
    have hn : ((g.T - t : ℕ) : ℝ) ≤ g.T := by exact_mod_cast Nat.sub_le _ _
    have hnc : ((g.T - t : ℕ) : ℝ) * c ≤ g.T * c := mul_le_mul_of_nonneg_right hn hc0
    rw [abs_le]
    constructor
    · have := J_ge_of_bound g' hα.1 m (c := c) (d := |cG|) (fun s hs z => by
        have h1 := (abs_le.1 (hF' s hs (m s) (hm s hs.le) z)).1
        have hp := hα.1 s z
        have h2 := (abs_le.1 (hL' s hs z _ (redirect_mem_face (hy₀ s hs z) hp))).1
        have h3 := forbMass_nonneg (A := A s z) hp.1
        have hs' : s < g.T := hs
        show -c ≤ g.F s (m s) z + g'.L s z (α s z)
        rw [show g'.L s z (α s z) = _ from penalize_L hs' z _]
        nlinarith) (fun z => (abs_le.1 (hG' _ (hm g.T le_rfl) z)).1) _ t rfl y
      rw [hT'] at this
      linarith
    · have h1 := hα.2 t ht y γ hγ
      have := J_le_of_bound g' hγ m (c := c) (d := |cG|) (fun s hs z => by
        have hrow : ∀ w, ¬ A s z w → γ s z w = 0 := hγA s hs z
        have hface : γ s z ∈ g.face A s z := ⟨hγ s z, hrow⟩
        have e1 := (abs_le.1 (hF' s hs (m s) (hm s hs.le) z)).2
        have e2 := (abs_le.1 (hL' s hs z _ hface)).2
        show g.F s (m s) z + g'.L s z (γ s z) ≤ c
        rw [show g'.L s z (γ s z) = _ from penalize_L_of_zero (g := g) hs z hrow]
        linarith) (fun z => (abs_le.1 (hG' _ (hm g.T le_rfl) z)).2) _ t rfl y
      rw [hT'] at this
      linarith
  -- suppose `α` uses a forbidden move
  intro t ht x y hy
  by_contra hne
  have hp := hα.1 t x
  set p := α t x
  set f := forbMass (A t x) p
  have hf : 0 < f := lt_of_lt_of_le (lt_of_le_of_ne (hp.1 y) (Ne.symm hne)) (le_forbMass hp.1 hy)
  set β : Policy X := fun s z => if s = t ∧ z = x then redirect (A t x) (y₀ t x) p else α s z
  have hβ : β.Admissible := fun s z => by
    simp only [β]
    split_ifs
    · exact face_subset (g := g) A t x (redirect_mem_face (hy₀ t ht x) hp)
    · exact hα.1 s z
  have hβt : β t x = redirect (A t x) (y₀ t x) p := by simp [β]
  have hcont : ∀ w, g'.J β m (t + 1) w = g'.J α m (t + 1) w :=
    J_congr rfl rfl rfl m (fun s hs _ z => by
      have : β s z = α s z := by simp only [β]; rw [ite_eq_right (by omega)]
      exact ⟨this, by rw [this]⟩) (t + 1) le_rfl
  have hopt := hα.2 t ht.le x β hβ
  rw [g'.J_of_lt α m ht, g'.J_of_lt β m ht, hβt] at hopt
  simp_rw [hcont] at hopt
  rw [penalize_L ht, penalize_L ht, forbMass_redirect (hy₀ t ht x),
    redirect_eq_self _ (fun w hw => (redirect_mem_face (g := g) (hy₀ t ht x) hp).2 w hw)] at hopt
  have hred := sum_redirect_mul_le (A := A t x) (y₀ t x) hp.1
    (W := g'.J α m (t + 1)) (fun w => hWbd (t + 1) ht w)
  have : 2 * C * f < K * f := mul_lt_mul_of_pos_right hK hf
  linarith

/-- **Exact penalty, both directions.** For penalties above the threshold, the
Bellman-optimal policies of the penalized game against any path of
distributions are exactly the admissible policies that respect `A` and are
optimal among admissible constrained policies from every date `t ≤ T` and
state. -/
theorem penalty_exact_iff (A : ℕ → X → X → Prop) (y₀ : ℕ → X → X)
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ K₀, ∀ K > K₀, ∀ α m, (∀ t ≤ g.T, m t ∈ g.distSet) →
      ((g.penalize A y₀ K).IsBellmanOptimal α m ↔
        α.Admissible ∧ g.Respects A α ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible →
          g.Respects A β → g.J α m t x ≤ g.J β m t x) := by
  obtain ⟨K₀, hK₀⟩ := penalty_exact A y₀ hy₀ hLc hF hG
  refine ⟨K₀, fun K hK α m hm => ⟨fun h => ?_, fun ⟨hα, hαA, hopt⟩ => ?_⟩⟩
  · have hαA := hK₀ K hK α m h hm
    refine ⟨h.1, hαA, fun t ht x β hβ hβA => ?_⟩
    rw [← J_penalize (y₀ := y₀) (K := K) hαA, ← J_penalize (y₀ := y₀) (K := K) hβA]
    exact h.2 t ht x β hβ
  · have := nonempty_of_game g
    obtain ⟨α', hα'⟩ := (g.penalize A y₀ K).exists_isBellmanOptimal
      (fun t x => continuousOn_penalize hy₀ hLc K t x) m
    have hα'A := hK₀ K hK α' m hα' hm
    refine ⟨hα, fun t ht x β hβ => ?_⟩
    rw [J_penalize (y₀ := y₀) (K := K) hαA]
    calc g.J α m t x ≤ g.J α' m t x := hopt t ht x α' hα'.1 hα'A
      _ = (g.penalize A y₀ K).J α' m t x := (J_penalize hα'A m t x).symm
      _ ≤ (g.penalize A y₀ K).J β m t x := hα'.2 t ht x β hβ

/-! ### Existence -/

/-- **Existence of a constrained mean field equilibrium** (forbidden
transitions): if at every date `t < T` every state has an allowed move, each
`L t x` (`t < T`) is continuous and convex on the face of allowed rows, and
each `F t` (`t < T`) and `G` is continuous on the simplex, there is a
constrained equilibrium `(α, m)`, and `α` is optimal among admissible
constrained policies for an individual starting at any date `t ≤ T` and any
state. -/
theorem exists_constrained_equilibrium (A : ℕ → X → X → Prop)
    (hA : ∀ t < g.T, ∀ x, ∃ y, A t x y)
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsConstrainedEquilibrium A α m ∧
      ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible → g.Respects A β →
        g.J α m t x ≤ g.J β m t x := by
  have := nonempty_of_game g
  have hsel : ∀ t x, ∃ y, t < g.T → A t x y := fun t x => by
    by_cases ht : t < g.T
    · obtain ⟨y, hy⟩ := hA t ht x
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary X, fun h => absurd h ht⟩
  choose y₀ hy₀ using hsel
  have hy₀' : ∀ t < g.T, ∀ x, A t x (y₀ t x) := fun t ht x => hy₀ t x ht
  obtain ⟨K₀, hK₀⟩ := penalty_exact A y₀ hy₀' hLc hF hG
  set K := |K₀| + 1
  have hK : K > K₀ := by have := le_abs_self K₀; simp only [K]; linarith
  set g' := g.penalize A y₀ K
  have hLc' : ∀ t < g'.T, ∀ x, ContinuousOn (g'.L t x) g'.distSet :=
    fun t _ x => continuousOn_penalize hy₀' hLc K t x
  have hLconv' : ∀ t < g'.T, ∀ x, ConvexOn ℝ g'.distSet (g'.L t x) :=
    fun t ht x => convexOn_penalize hy₀' hLconv K t ht x
  obtain ⟨α, m, heq, hbell⟩ := g'.exists_bellman_equilibrium_of_simplex hLc' hLconv' hF hG
  have hm : ∀ t ≤ g.T, m t ∈ g.distSet := fun t ht => by
    rw [heq.consistent t ht]
    exact g'.flow_isDist heq.admissible t
  have hαA := hK₀ K hK α m hbell hm
  refine ⟨α, m, ⟨heq.admissible, hαA, fun t ht => (heq.consistent t ht).trans (flow_penalize α t), fun β hβ hβA => ?_⟩,
    fun t ht x β hβ hβA => ?_⟩
  · rw [← cost_penalize (y₀ := y₀) (K := K) hαA, ← cost_penalize (y₀ := y₀) (K := K) hβA]
    exact heq.optimal β hβ
  · rw [← J_penalize (y₀ := y₀) (K := K) hαA, ← J_penalize (y₀ := y₀) (K := K) hβA]
    exact hbell.2 t ht x β hβ

/-- With nothing forbidden, constrained equilibria are exactly the mean field
equilibria of `IsEquilibrium`. -/
theorem isConstrainedEquilibrium_true_iff {α : Policy X} {m : ℕ → X → ℝ} :
    g.IsConstrainedEquilibrium (fun _ _ _ => True) α m ↔ g.IsEquilibrium α m := by
  have hR : ∀ β : Policy X, g.Respects (fun _ _ _ => True) β :=
    fun β t _ x y hy => absurd trivial hy
  exact ⟨fun h => ⟨h.admissible, h.consistent, fun β hβ => h.optimal β hβ (hR β)⟩,
    fun h => ⟨h.admissible, hR α, h.consistent, fun β hβ _ => h.optimal β hβ⟩⟩

/-! ### Uniqueness of the path (Lasry–Lions) -/

/-- **Lasry–Lions duality inequality for constrained equilibria.** -/
theorem constrained_sum_nonpos {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m') :
    ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) ≤ 0 := by
  have h1 := h.optimal α' h'.admissible h'.respects
  have h2 := h'.optimal α h.admissible h.respects
  unfold cost at h1 h2
  rw [g.envCost_congr (μ := g.flow α) (μ' := m) fun t ht => (h.consistent t ht).symm,
    g.envCost_congr (μ := g.flow α') (μ' := m') fun t ht => (h'.consistent t ht).symm] at h1
  rw [g.envCost_congr (μ := g.flow α) (μ' := m) fun t ht => (h.consistent t ht).symm,
    g.envCost_congr (μ := g.flow α') (μ' := m') fun t ht => (h'.consistent t ht).symm] at h2
  have key : ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) =
      (g.envCost m m - g.envCost m' m) + (g.envCost m' m' - g.envCost m m') := by
    unfold envCost
    rw [show ∀ a b c d e f g h : ℝ, (a + b) - (c + d) + ((e + f) - (g + h)) =
      (a - c + (e - g)) + (b - d + (f - h)) from fun _ _ _ _ _ _ _ _ => by ring]
    congr 1
    · rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    · rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
  rw [key]
  linarith

/-- **Lasry–Lions uniqueness before the horizon with forbidden transitions**:
if every `F t` (`t < T`) is strictly monotone and `G` is monotone on
distributions, two constrained equilibria have the same distribution at every
date before the horizon. -/
theorem constrained_lasryLions {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m')
    (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : Monotone' g.G) :
    ∀ t < g.T, m t = m' t := by
  have hd : ∀ t ≤ g.T, IsDist (m t) ∧ IsDist (m' t) := fun t ht =>
    ⟨(h.consistent t ht) ▸ g.flow_isDist h.admissible t,
      (h'.consistent t ht) ▸ g.flow_isDist h'.admissible t⟩
  have hsum := constrained_sum_nonpos h h'
  have hGnn := hG _ _ (hd g.T le_rfl).1 (hd g.T le_rfl).2
  have hnn : ∀ t ∈ range g.T,
      0 ≤ ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) := fun t ht => by
    have ht' := (mem_range.1 ht).le
    by_cases heq : m t = m' t
    · simp [heq]
    · exact (hF t (mem_range.1 ht) _ _ (hd t ht').1 (hd t ht').2 heq).le
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm (by linarith) (sum_nonneg hnn))
  intro t ht
  by_contra heq
  have := hF t ht _ _ (hd t ht.le).1 (hd t ht.le).2 heq
  rw [hzero t (mem_range.2 ht)] at this
  exact lt_irrefl _ this

/-- **Lasry–Lions uniqueness with forbidden transitions**: if every `F t`
(`t < T`) and `G` are strictly monotone on distributions, any two constrained
equilibria have the same distribution path up to the horizon. -/
theorem constrained_common_path {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m')
    (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : StrictMonotone' g.G) :
    ∀ t ≤ g.T, m t = m' t := by
  have hd : ∀ t ≤ g.T, IsDist (m t) ∧ IsDist (m' t) := fun t ht =>
    ⟨(h.consistent t ht) ▸ g.flow_isDist h.admissible t,
      (h'.consistent t ht) ▸ g.flow_isDist h'.admissible t⟩
  have hsum := constrained_sum_nonpos h h'
  have hnn : ∀ t ∈ range g.T,
      0 ≤ ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) := fun t ht => by
    have ht' := (mem_range.1 ht).le
    by_cases heq : m t = m' t
    · simp [heq]
    · exact (hF t (mem_range.1 ht) _ _ (hd t ht').1 (hd t ht').2 heq).le
  have hGnn : 0 ≤ ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) := by
    by_cases heq : m g.T = m' g.T
    · simp [heq]
    · exact (hG _ _ (hd g.T le_rfl).1 (hd g.T le_rfl).2 heq).le
  have hS := sum_nonneg hnn
  intro t ht
  by_contra heq
  rcases ht.lt_or_eq with ht | rfl
  · have hzero := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm (by linarith) hS)
    have := hF t ht _ _ (hd t ht.le).1 (hd t ht.le).2 heq
    rw [hzero t (mem_range.2 ht)] at this
    exact lt_irrefl _ this
  · have := hG _ _ (hd g.T le_rfl).1 (hd g.T le_rfl).2 heq
    linarith

/-- With nothing forbidden every face is the whole simplex. -/
theorem face_true (t : ℕ) (x : X) : g.face (fun _ _ _ => True) t x = g.distSet := by
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => absurd trivial hy⟩⟩

/-- **Existence and uniqueness of the constrained equilibrium path**: under the
hypotheses of `exists_constrained_equilibrium`, if moreover every `F t`
(`t < T`) and `G` are strictly monotone on distributions, a constrained
equilibrium exists and every constrained equilibrium has its distribution
path up to the horizon. -/
theorem exists_unique_constrained_path (A : ℕ → X → X → Prop)
    (hA : ∀ t < g.T, ∀ x, ∃ y, A t x y)
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsConstrainedEquilibrium A α m ∧
      ∀ α' m', g.IsConstrainedEquilibrium A α' m' → ∀ t ≤ g.T, m' t = m t := by
  obtain ⟨α, m, h, -⟩ := g.exists_constrained_equilibrium A hA hLc hLconv hF hG
  exact ⟨α, m, h, fun α' m' h' => constrained_common_path h' h hFm hGm⟩

/-- The nonemptiness hypothesis is necessary: if some state has no allowed
move at a date before the horizon, no admissible policy respects `A`. -/
theorem not_respects_of_empty {A : ℕ → X → X → Prop} {t : ℕ} (ht : t < g.T) {x : X}
    (hx : ∀ y, ¬ A t x y) {β : Policy X} (hβ : β.Admissible) : ¬ g.Respects A β := by
  intro h
  have := (hβ t x).2
  rw [sum_eq_zero fun y _ => h t ht x y (hx y)] at this
  exact zero_ne_one this

/-- Hence without an allowed move at some `(t, x)` with `t < T` there is no
constrained equilibrium. -/
theorem not_exists_constrained_equilibrium {A : ℕ → X → X → Prop} {t : ℕ} (ht : t < g.T)
    {x : X} (hx : ∀ y, ¬ A t x y) : ¬ ∃ α m, g.IsConstrainedEquilibrium A α m :=
  fun ⟨_, _, h⟩ => not_respects_of_empty ht hx h.admissible h.respects

end Game

/-! ### Example: a one-way road -/

/-- **A one-way road.** Two states, one period, uniform start, no control or
congestion cost, terminal cost `1` in state `1`. From state `0` every move is
allowed; from state `1` the only allowed move is to stay. -/
noncomputable def oneWay : Game (Fin 2) where
  T := 1
  m₀ := fun _ => 1 / 2
  L := fun _ _ _ => 0
  F := fun _ _ _ => 0
  G := fun _ x => if x = 1 then 1 else 0
  m₀_dist := ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- The allowed moves of `oneWay`: anywhere from `0`, only to `1` from `1`. -/
def oneWayA : ℕ → Fin 2 → Fin 2 → Prop := fun _ x y => x = 0 ∨ y = 1

theorem oneWay_cost (β : Policy (Fin 2)) (m : ℕ → Fin 2 → ℝ) :
    oneWay.cost β m = 1 / 2 * β 0 0 1 + 1 / 2 * β 0 1 1 := by
  unfold Game.cost Game.controlCost Game.envCost
  have e : oneWay.flow β 1 = fun y => ∑ x, oneWay.m₀ x * β 0 x y := rfl
  simp only [show oneWay.T = 1 from rfl, e, sum_range_one]
  simp [oneWay, Fin.sum_univ_two]

theorem oneWay_flow_stay (t : ℕ) : oneWay.flow stay t = fun _ => 1 / 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x'
    show ∑ x, oneWay.flow stay t x * stay t x x' = 1 / 2
    rw [ih]
    fin_cases x' <;> simp [stay]

/-- **The constraint binds** in `oneWay`: staying put is a constrained
equilibrium, and no constrained equilibrium is an (unconstrained) mean field
equilibrium, since without the constraint everyone would move to state `0`. -/
theorem oneWay_constrained :
    oneWay.IsConstrainedEquilibrium oneWayA stay (fun _ _ => 1 / 2) ∧
      ∀ α m, oneWay.IsConstrainedEquilibrium oneWayA α m → ¬ oneWay.IsEquilibrium α m := by
  have hresp : ∀ β : Policy (Fin 2), β.Admissible → oneWay.Respects oneWayA β →
      1 / 2 ≤ oneWay.cost β (fun _ _ => 1 / 2) ∧ ∀ m, 1 / 2 ≤ oneWay.cost β m := by
    intro β hβ hA
    have h10 : β 0 1 0 = 0 := hA 0 (by decide) 1 0 (by simp [oneWayA])
    have hs := (hβ 0 1).2
    simp only [Fin.sum_univ_two, h10, zero_add] at hs
    have h01 := (hβ 0 0).1 1
    refine ⟨?_, fun m => ?_⟩ <;> rw [oneWay_cost, hs] <;> linarith
  refine ⟨⟨stay_admissible, ?_, fun t _ => (oneWay_flow_stay t).symm, fun β hβ hβA => ?_⟩,
    fun α m hc he => ?_⟩
  · intro t _ x y hy
    simp only [oneWayA, not_or] at hy
    fin_cases x <;> fin_cases y <;> simp_all [stay]
  · have := (hresp β hβ hβA).1
    rw [oneWay_cost] at this ⊢
    rw [oneWay_cost]
    norm_num [stay]
    linarith
  · set γ : Policy (Fin 2) := fun _ _ y => if y = 0 then 1 else 0
    have hγ : γ.Admissible := fun _ _ =>
      ⟨fun y => by simp only [γ]; split_ifs <;> norm_num, by simp [γ]⟩
    have h1 := he.optimal γ hγ
    have h2 := (hresp α hc.admissible hc.respects).2 m
    rw [oneWay_cost, oneWay_cost] at h1
    rw [oneWay_cost] at h2
    norm_num [γ] at h1
    linarith

end MFG

end Econ
