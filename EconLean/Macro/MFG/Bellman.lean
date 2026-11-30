/-
# Bellman-optimal mean field equilibria

Gomes–Mohr–Souza, "Discrete time, finite state space mean field games",
J. Math. Pures Appl. 93 (2010), §2; Puterman, *Markov Decision Processes*, §4.

`IsEquilibrium` (in `MFG/LasryLions`) asks that the equilibrium policy
minimise the **population's** expected cost against the distribution path.
At states the population never reaches this says nothing, so an equilibrium
policy may act suboptimally there. This file closes that gap.

**Objects.** Against a fixed path `m`, `J β m t x` is the cost-to-go of a
single agent who is in state `x` at date `t` and follows `β` from then on;
`V m t x` is the value function from backward induction (Bellman equation),
the least such cost-to-go. `IsBellmanOptimal α m` asks that `α` attain `V`
at **every** date `t ≤ T` and state, i.e. that `α` is optimal for an individual
starting anywhere (subgame perfection with the population path held fixed, as in
Gomes–Mohr–Souza; not robustness to off-path population distributions).

**Results.**
* `V_le_J`: no admissible policy beats the value function.
* `exists_isBellmanOptimal`: against any path a Bellman-optimal policy exists.
* `cost_eq_sum_J`: the population cost is the `m₀`-average of the cost-to-go.
* `exists_bellmanOptimal`: a Bellman-optimal admissible policy exists.
* `refine_equilibrium`: any equilibrium `(α, m)` can be modified at the
  unreached states only into an equilibrium `(α', m)` with the same
  distribution path whose policy is Bellman-optimal.
* `exists_bellman_equilibrium`: under the hypotheses of
  `exists_equilibrium`, a Bellman-optimal (subgame-perfect) mean field
  equilibrium exists.

**Proof idea.** By a performance-difference identity the population's cost
gap to a Bellman-optimal policy is the flow-weighted sum of the one-step
Bellman gaps of `α`. Population optimality makes it `≤ 0`, so every gap at a
reached state vanishes. Replacing the rows at unreached states by Bellman
minimisers leaves the flow unchanged and makes the cost-to-go equal to `V`
everywhere.

**Scope.** As in `MFG/Existence`: finite states, finite horizon, real-valued
costs, Markov policies. Only continuity of each `L t x` on the simplex is used
here (to get minimisers); existence of the underlying equilibrium is
`exists_equilibrium`.
-/
module

public import EconLean.Macro.MFG.Existence

@[expose] public section

namespace Econ

namespace MFG

open Finset Set

variable {X : Type*} [Fintype X]

namespace Game

variable (g : Game X)

/-- **Cost-to-go** of an agent in state `x` at date `t` following `β` against
the path `m`: flow cost `F_t(m_t)(x) + L_t(x, β_t(x))` plus the expected
continuation, and the terminal cost `G(m_T)(x)` from `T` on. -/
noncomputable def J (β : Policy X) (m : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  if _h : t < g.T then
    g.F t (m t) x + g.L t x (β t x) + ∑ y, β t x y * J β m (t + 1) y
  else g.G (m g.T) x
termination_by g.T - t
decreasing_by omega

theorem J_of_lt (β : Policy X) (m : ℕ → X → ℝ) {t : ℕ} (ht : t < g.T) (x : X) :
    g.J β m t x = g.F t (m t) x + g.L t x (β t x) + ∑ y, β t x y * g.J β m (t + 1) y := by
  rw [J]; simp only [ht, ↓reduceDIte]

theorem J_of_ge (β : Policy X) (m : ℕ → X → ℝ) {t : ℕ} (ht : g.T ≤ t) (x : X) :
    g.J β m t x = g.G (m g.T) x := by
  rw [J]; simp only [not_lt.2 ht, ↓reduceDIte]

/-- The one-step Bellman objective: choose next-state probabilities `p` at
`(t, x)` facing the continuation `W`. -/
noncomputable def bellObj (m : ℕ → X → ℝ) (t : ℕ) (x : X) (W : X → ℝ) (p : X → ℝ) : ℝ :=
  g.F t (m t) x + g.L t x p + ∑ y, p y * W y

/-- **The value function** by backward induction: the least one-step
objective over the simplex, and `G(m_T)` from `T` on. -/
noncomputable def V (m : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  if _h : t < g.T then
    sInf (g.bellObj m t x (fun y => V m (t + 1) y) '' g.distSet)
  else g.G (m g.T) x
termination_by g.T - t
decreasing_by omega

theorem V_of_lt (m : ℕ → X → ℝ) {t : ℕ} (ht : t < g.T) (x : X) :
    g.V m t x = sInf (g.bellObj m t x (g.V m (t + 1)) '' g.distSet) := by
  rw [V]; simp only [ht, ↓reduceDIte]

theorem V_of_ge (m : ℕ → X → ℝ) {t : ℕ} (ht : g.T ≤ t) (x : X) :
    g.V m t x = g.G (m g.T) x := by
  rw [V]; simp only [not_lt.2 ht, ↓reduceDIte]

/-- A policy is **Bellman-optimal** against `m` if it is admissible and from
every date `t ≤ T` and state its cost-to-go is the least among admissible
policies. (The path `m` is held fixed: this is sequential rationality of an
individual, not robustness to off-path population distributions as in
Markov-perfect or master-equation notions.) -/
def IsBellmanOptimal (α : Policy X) (m : ℕ → X → ℝ) : Prop :=
  α.Admissible ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible → g.J α m t x ≤ g.J β m t x

theorem isBellmanOptimal_iff (α : Policy X) (m : ℕ → X → ℝ) :
    g.IsBellmanOptimal α m ↔
      α.Admissible ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible → g.J α m t x ≤ g.J β m t x :=
  Iff.rfl

variable {g}

theorem continuousOn_bellObj (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) (t : ℕ) (x : X) (W : X → ℝ) :
    ContinuousOn (g.bellObj m t x W) g.distSet := by
  unfold bellObj
  exact (continuousOn_const.add (hLc t x)).add
    (continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const).continuousOn

theorem distSet_nonempty [Nonempty X] : g.distSet.Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨fun y => if y = x₀ then 1 else 0,
    fun y => by show (0 : ℝ) ≤ if y = x₀ then 1 else 0; split_ifs <;> norm_num,
    by rw [sum_ite_eq']; simp⟩

/-- The Bellman minimum is attained. -/
theorem exists_isLeast_bellObj [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) (t : ℕ) (x : X) (W : X → ℝ) :
    ∃ p ∈ g.distSet, IsLeast (g.bellObj m t x W '' g.distSet) (g.bellObj m t x W p) := by
  obtain ⟨p, hp, hmin⟩ := g.isCompact_distSet.exists_isMinOn distSet_nonempty
    (continuousOn_bellObj hLc m t x W)
  exact ⟨p, hp, ⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmin hq⟩

theorem V_le_bellObj [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) {t : ℕ} (ht : t < g.T) (x : X) {p : X → ℝ} (hp : p ∈ g.distSet) :
    g.V m t x ≤ g.bellObj m t x (g.V m (t + 1)) p := by
  rw [g.V_of_lt m ht]
  obtain ⟨q, _, hq⟩ := exists_isLeast_bellObj hLc m t x (g.V m (t + 1))
  exact csInf_le hq.bddBelow ⟨p, hp, rfl⟩

/-- **No admissible policy beats the value function.** -/
theorem J_ge_V [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) {β : Policy X} (hβ : β.Admissible) :
    ∀ n t, g.T - t = n → ∀ x, g.V m t x ≤ g.J β m t x := by
  intro n
  induction n with
  | zero =>
    intro t ht x
    rw [g.V_of_ge m (by omega), g.J_of_ge β m (by omega)]
  | succ n ih =>
    intro t ht x
    have hlt : t < g.T := by omega
    refine (V_le_bellObj hLc m hlt x (hβ t x)).trans ?_
    rw [g.J_of_lt β m hlt]
    unfold bellObj
    have := sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) y) ((hβ t x).1 y)
    linarith

/-- **No admissible policy beats the value function** (at every date and state). -/
theorem V_le_J [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) {β : Policy X} (hβ : β.Admissible) (t : ℕ) (x : X) :
    g.V m t x ≤ g.J β m t x :=
  J_ge_V hLc m hβ _ t rfl x

/-- **A Bellman-optimal policy exists**: choose a minimiser of the one-step
objective at every date and state. -/
theorem exists_bellmanOptimal [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) :
    ∃ α : Policy X, α.Admissible ∧ ∀ t ≤ g.T, ∀ x, g.J α m t x = g.V m t x := by
  choose p hp hleast using fun (t : ℕ) (x : X) =>
    exists_isLeast_bellObj hLc m t x (g.V m (t + 1))
  refine ⟨p, fun t x => hp t x, ?_⟩
  suffices ∀ n t, g.T - t = n → t ≤ g.T → ∀ x, g.J p m t x = g.V m t x from
    fun t ht x => this _ t rfl ht x
  intro n
  induction n with
  | zero =>
    intro t ht ht' x
    rw [g.V_of_ge m (by omega), g.J_of_ge p m (by omega)]
  | succ n ih =>
    intro t ht _ x
    have hlt : t < g.T := by omega
    rw [g.J_of_lt p m hlt, g.V_of_lt m hlt, (hleast t x).csInf_eq]
    unfold bellObj
    congr 1
    exact sum_congr rfl fun y _ => by rw [ih (t + 1) (by omega) (by omega) y]

/-- Against any path, a **Bellman-optimal policy exists** (for continuous control costs). -/
theorem exists_isBellmanOptimal [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) : ∃ α : Policy X, g.IsBellmanOptimal α m := by
  obtain ⟨α, hα, hJ⟩ := exists_bellmanOptimal hLc m
  exact ⟨α, hα, fun t ht x β hβ => by rw [hJ t ht x]; exact V_le_J hLc m hβ t x⟩

/-- **Population cost from the cost-to-go**: for `t ≤ T`,
`Σ_x μ_t(x) J_t(x)` is the flow-weighted cost from `t` on. -/
theorem sum_flow_mul_J (β : Policy X) (m : ℕ → X → ℝ) :
    ∀ n t, g.T - t = n → t ≤ g.T →
      ∑ x, g.flow β t x * g.J β m t x =
        ∑ s ∈ Ico t g.T, ∑ x, g.flow β s x * (g.F s (m s) x + g.L s x (β s x)) +
          ∑ x, g.flow β g.T x * g.G (m g.T) x := by
  intro n
  induction n with
  | zero =>
    intro t ht ht'
    have e : t = g.T := by omega
    subst e
    simp only [Ico_self, sum_empty, zero_add]
    exact sum_congr rfl fun x _ => by rw [g.J_of_ge β m le_rfl]
  | succ n ih =>
    intro t ht _
    have hlt : t < g.T := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt, add_assoc, ← ih (t + 1) (by omega) (by omega)]
    have hflow : ∀ y, g.flow β (t + 1) y = ∑ x, g.flow β t x * β t x y := fun _ => rfl
    simp_rw [g.J_of_lt β m hlt, hflow, sum_mul, mul_add, sum_add_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- **The population cost is the `m₀`-average of the cost-to-go.** -/
theorem cost_eq_sum_J (β : Policy X) (m : ℕ → X → ℝ) :
    g.cost β m = ∑ x, g.m₀ x * g.J β m 0 x := by
  have h := sum_flow_mul_J (g := g) β m g.T 0 (by omega) (Nat.zero_le _)
  rw [show (∑ x, g.m₀ x * g.J β m 0 x) = ∑ x, g.flow β 0 x * g.J β m 0 x from rfl, h,
    ← range_eq_Ico]
  unfold cost controlCost envCost
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun s _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

/-- The one-step Bellman gap of `β` at `(t, x)`. -/
noncomputable def gap (β : Policy X) (m : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  g.bellObj m t x (g.V m (t + 1)) (β t x) - g.V m t x

/-- **Performance difference**: the flow-weighted excess of the cost-to-go
over the value function is the flow-weighted sum of the Bellman gaps. -/
theorem sum_flow_mul_J_sub_V (β : Policy X) (m : ℕ → X → ℝ) :
    ∀ n t, g.T - t = n → t ≤ g.T →
      ∑ x, g.flow β t x * (g.J β m t x - g.V m t x) =
        ∑ s ∈ Ico t g.T, ∑ x, g.flow β s x * g.gap β m s x := by
  intro n
  induction n with
  | zero =>
    intro t ht ht'
    have e : t = g.T := by omega
    subst e
    simp only [Ico_self, sum_empty]
    exact sum_eq_zero fun x _ => by rw [g.J_of_ge β m le_rfl, g.V_of_ge m le_rfl]; ring
  | succ n ih =>
    intro t ht _
    have hlt : t < g.T := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt, ← ih (t + 1) (by omega) (by omega)]
    have hflow : ∀ y, g.flow β (t + 1) y = ∑ x, g.flow β t x * β t x y := fun _ => rfl
    simp_rw [hflow, sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold gap bellObj
    rw [g.J_of_lt β m hlt]
    have e : ∑ y, β t x y * g.J β m (t + 1) y = ∑ y, β t x y * g.V m (t + 1) y +
        ∑ y, β t x y * (g.J β m (t + 1) y - g.V m (t + 1) y) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [mul_assoc]
    rw [← mul_sum]
    ring

/-- A game has a nonempty state space (its initial distribution sums to `1`). -/
theorem nonempty_of_game (g : Game X) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  have := g.m₀_dist.2
  rw [univ_eq_empty, sum_empty] at this
  exact zero_ne_one this

theorem gap_nonneg [Nonempty X] (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (m : ℕ → X → ℝ) {β : Policy X} (hβ : β.Admissible) {t : ℕ} (ht : t < g.T) (x : X) :
    0 ≤ g.gap β m t x :=
  sub_nonneg.2 (V_le_bellObj hLc m ht x (hβ t x))

/-- **Equilibria have zero Bellman gap at reached states.** -/
theorem flow_mul_gap_eq_zero (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m) {t : ℕ} (ht : t < g.T) (x : X) :
    g.flow α t x * g.gap α m t x = 0 := by
  have := nonempty_of_game g
  obtain ⟨α₀, hα₀, hJ₀⟩ := exists_bellmanOptimal hLc m
  have hle := h.optimal α₀ hα₀
  rw [cost_eq_sum_J, cost_eq_sum_J] at hle
  have hpd := sum_flow_mul_J_sub_V (g := g) α m g.T 0 (by omega) (Nat.zero_le _)
  have e0 : ∑ x, g.flow α 0 x * (g.J α m 0 x - g.V m 0 x) =
      ∑ x, g.m₀ x * g.J α m 0 x - ∑ x, g.m₀ x * g.J α₀ m 0 x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [hJ₀ 0 (Nat.zero_le _) x]; show g.m₀ x * _ = _; ring
  rw [e0, ← range_eq_Ico] at hpd
  have hnn : ∀ s ∈ range g.T, ∀ y ∈ (Finset.univ : Finset X),
      0 ≤ g.flow α s y * g.gap α m s y := fun s hs y _ =>
    mul_nonneg ((g.flow_isDist h.admissible s).1 y)
      (gap_nonneg hLc m h.admissible (mem_range.1 hs) y)
  have htot : ∑ s ∈ range g.T, ∑ y, g.flow α s y * g.gap α m s y = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun s hs => sum_nonneg (hnn s hs))
  have h1 := (sum_eq_zero_iff_of_nonneg fun s hs => sum_nonneg (hnn s hs)).1 htot t
    (mem_range.2 ht)
  exact (sum_eq_zero_iff_of_nonneg (hnn t (mem_range.2 ht))).1 h1 x (mem_univ x)

/-- **Refining an equilibrium to a Bellman-optimal one.** Any mean field
equilibrium `(α, m)` can be changed at the states the population does not
reach (only) into an equilibrium `(α', m)`, with the same path `m`, whose
policy is Bellman-optimal: optimal for an individual starting from any date
`t ≤ T` and any state. -/
theorem refine_equilibrium (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m) :
    ∃ α' : Policy X, g.IsEquilibrium α' m ∧ g.IsBellmanOptimal α' m ∧
      ∀ t x, g.flow α t x ≠ 0 → α' t x = α t x := by
  classical
  have := nonempty_of_game g
  obtain ⟨α₀, hα₀, hJ₀⟩ := exists_bellmanOptimal hLc m
  let α' : Policy X := fun t x => if g.flow α t x = 0 then α₀ t x else α t x
  have hrow : ∀ t x, g.flow α t x ≠ 0 → α' t x = α t x := fun t x hx => by
    simp only [α', hx, ↓reduceIte]
  have hadm : α'.Admissible := fun t x => by
    by_cases hx : g.flow α t x = 0
    · simp only [α', hx, ↓reduceIte]; exact hα₀ t x
    · rw [hrow t x hx]; exact h.admissible t x
  have hflow : ∀ t, g.flow α' t = g.flow α t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext y
      show ∑ x, g.flow α' t x * α' t x y = ∑ x, g.flow α t x * α t x y
      refine sum_congr rfl fun x _ => ?_
      rw [ih]
      by_cases hx : g.flow α t x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [hrow t x hx]
  -- the Bellman-optimal rows attain the value function
  have hbell₀ : ∀ t < g.T, ∀ x, g.bellObj m t x (g.V m (t + 1)) (α₀ t x) = g.V m t x :=
    fun t ht x => by
      rw [← hJ₀ t ht.le x, g.J_of_lt α₀ m ht]
      unfold bellObj
      congr 1
      exact sum_congr rfl fun y _ => by rw [hJ₀ (t + 1) ht y]
  have hJ' : ∀ n t, g.T - t = n → t ≤ g.T → ∀ x, g.J α' m t x = g.V m t x := by
    intro n
    induction n with
    | zero =>
      intro t ht ht' x
      rw [g.V_of_ge m (by omega), g.J_of_ge α' m (by omega)]
    | succ n ih =>
      intro t ht _ x
      have hlt : t < g.T := by omega
      have e : g.J α' m t x = g.bellObj m t x (g.V m (t + 1)) (α' t x) := by
        rw [g.J_of_lt α' m hlt]
        unfold bellObj
        congr 1
        exact sum_congr rfl fun y _ => by rw [ih (t + 1) (by omega) (by omega) y]
      rw [e]
      by_cases hx : g.flow α t x = 0
      · simp only [α', hx, ↓reduceIte]; exact hbell₀ t hlt x
      · rw [hrow t x hx]
        have hz := flow_mul_gap_eq_zero hLc h hlt x
        have : g.gap α m t x = 0 := (mul_eq_zero.1 hz).resolve_left hx
        unfold gap at this
        linarith
  have hJV : ∀ t ≤ g.T, ∀ x, g.J α' m t x = g.V m t x := fun t ht x => hJ' _ t rfl ht x
  refine ⟨α', ⟨hadm, fun t ht => by rw [hflow t]; exact h.consistent t ht, fun β hβ => ?_⟩,
    ⟨hadm, fun t ht x β hβ => by rw [hJV t ht x]; exact V_le_J hLc m hβ t x⟩, hrow⟩
  rw [cost_eq_sum_J, cost_eq_sum_J]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (g.m₀_dist.1 x)
  rw [hJV 0 (Nat.zero_le _) x]
  exact J_ge_V hLc m hβ _ 0 rfl x

/-- **Existence of a Bellman-optimal (subgame-perfect) mean field
equilibrium**: under the hypotheses of `exists_equilibrium` there is an
equilibrium `(α, m)` whose policy is optimal for an individual starting from
every date `t ≤ T` and every state, reached or not. -/
theorem exists_bellman_equilibrium (hLc : ∀ t x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t, Continuous (g.F t)) (hG : Continuous g.G) :
    ∃ α m, g.IsEquilibrium α m ∧ g.IsBellmanOptimal α m := by
  obtain ⟨α, m, h⟩ := g.exists_equilibrium hLc hLconv hF hG
  obtain ⟨α', h', hb, -⟩ := refine_equilibrium hLc h
  exact ⟨α', m, h', hb⟩

end Game

end MFG

end Econ
