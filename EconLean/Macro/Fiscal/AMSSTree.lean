/-
# Multi-period tax smoothing with risk-free debt on an event tree

Barro's model on an event tree: the exogenous-rate benchmark of AMSS.

Barro (1979), "On the Determination of the Public Debt", JPE; Aiyagari,
Marcet, Sargent and Seppälä (2002), "Optimal Taxation without
State-Contingent Debt", JPE; Ljungqvist–Sargent, *Recursive Macroeconomic
Theory*, ch. 16–17.

**Setting.** `Macro/Fiscal/AMSS.lean` treats one step. Here the full finite
horizon `0, …, T`. Each period a state `s ∈ S` is drawn i.i.d. with
probability `π s > 0`; a node of the event tree is a history `h : List S`,
newest state first, so the children of `h` are `s :: h` and its probability
is `prob h = ∏ π`. Spending `g h` is an arbitrary function of the history.
Only **risk-free** one-period debt is traded: at each node `h` before `T` the
government issues `b h` at price `1/R`, owed in every successor state. The
budget at node `h` is
`τ h = g h + (debt owed at h) − b h / R` (`tax`), where the debt owed is
`b₀` at the root and `b (parent)` otherwise, and no debt is issued at `T`.
Tax revenue `τ` costs `C τ` (Barro's reduced form). The government minimizes
`J b = Σ_{t ≤ T} βᵗ Σ_{|h| = t} prob h · C(τ h)` (`J`).

**Results.**
* `isOptimal_euler`: if `b` is optimal and `C` is differentiable, then at
  **every** node before `T`
  `C'(τ h) = β R Σ_s π s C'(τ (s :: h))` (the AMSS/Barro Euler equation).
* `euler_isOptimal`: conversely, with `C` convex, a policy satisfying the
  Euler equation at every node before `T` is optimal. So `isOptimal_iff`.
* `martingale_quad`: with quadratic cost and `β R = 1`, optimal **tax
  revenue is a martingale**: `τ h = Σ_s π s τ (s :: h)`.
* `expected_tax`, `expected_tax_of_optimal`: hence the expected tax at every
  date equals today's tax, `E₀ τ_t = τ₀` for all `t ≤ T`.
* `deterministic_constant`: without uncertainty (`S` a singleton), optimal
  taxes are constant over time (tax smoothing).
* `example_smoothing`: non-vacuity: three periods, debt `1`, no spending:
  issuing `2/3` then `1/3` (taxes `1/3` each period) is optimal.
* `example_stochastic`: non-vacuity with risk: two periods, a spending shock
  `g ∈ {0, 2}` tomorrow; saving (lending) `1/2` is optimal: tax `1/2` today,
  `3/2` or `−1/2` (a subsidy, penalized symmetrically by the quadratic cost)
  tomorrow. Taxes are a martingale but not constant.

**Deviations.** Barro's reduced form: tax *revenue* with a primitive cost `C`,
not distorting labour taxes derived from household optimization, so AMSS's
risk-adjusted martingale for the Ramsey multiplier and its asset accumulation
result are not formalized. i.i.d. shocks (spending `g` is an arbitrary
function of the history, but transition probabilities do not depend on the current state: no
general Markov `π : S → S → ℝ`) with full support; no ad hoc debt
limits (AMSS's binding limits are absent); finite horizon with zero terminal
debt imposed by issuing nothing at `T` (no transversality condition, so
nothing here carries over to AMSS's infinite-horizon results); constant gross
rate `R`; `β > 0` only (`β < 1` is not needed with a finite horizon). `C` is
assumed differentiable on all of `ℝ`. There is no general existence theorem
for an optimum: the martingale results hold for any optimal policy, and the
two examples exhibit optima.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section

namespace Econ
namespace AMSSTree

open Finset

/-- The environment: horizon, discounting, the gross rate, initial debt,
i.i.d. shock probabilities and spending on the event tree. -/
structure Env (S : Type*) [Fintype S] where
  T : ℕ
  β : ℝ
  R : ℝ
  b₀ : ℝ
  π : S → ℝ
  g : List S → ℝ
  hβ : 0 < β
  hR : 0 < R
  hπ : ∀ s, 0 < π s
  hπsum : ∑ s, π s = 1

variable {S : Type*} [Fintype S] (E : Env S)

namespace Env

/-- Probability of a history. -/
def prob (h : List S) : ℝ := (h.map E.π).prod

theorem prob_nil : E.prob [] = 1 := rfl

theorem prob_cons (s : S) (h : List S) : E.prob (s :: h) = E.π s * E.prob h := by
  simp [prob]

theorem prob_pos (h : List S) : 0 < E.prob h := by
  induction h with
  | nil => simp [prob]
  | cons s h ih => rw [prob_cons]; exact mul_pos (E.hπ s) ih

/-- Debt owed at node `h`: `b₀` at the root, the parent's issue otherwise. -/
def owed (b : List S → ℝ) : List S → ℝ
  | [] => E.b₀
  | _ :: h => b h

/-- The **budget constraint**: tax revenue at node `h`. -/
def tax (b : List S → ℝ) (h : List S) : ℝ :=
  E.g h + E.owed b h - if h.length < E.T then b h / E.R else 0

/-- Expected discounted cost of taxation. -/
def J (C : ℝ → ℝ) (b : List S → ℝ) : ℝ :=
  ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S, E.prob (List.ofFn v) * C (E.tax b (List.ofFn v))

/-- `b` is an optimal debt policy. -/
def IsOptimal (C : ℝ → ℝ) (b : List S → ℝ) : Prop := ∀ b', E.J C b ≤ E.J C b'

/-- The **Euler equation** at every node before `T`. -/
def Euler (C' : ℝ → ℝ) (b : List S → ℝ) : Prop :=
  ∀ h : List S, h.length < E.T →
    C' (E.tax b h) = E.β * E.R * ∑ s, E.π s * C' (E.tax b (s :: h))

/-- The tax change produced by a debt perturbation `Δ`. -/
def lin (Δ : List S → ℝ) (h : List S) : ℝ :=
  (match h with
    | [] => 0
    | _ :: h' => Δ h') - if h.length < E.T then Δ h / E.R else 0

theorem tax_add (b Δ : List S → ℝ) (ε : ℝ) (h : List S) :
    E.tax (b + ε • Δ) h = E.tax b h + ε * E.lin Δ h := by
  cases h with
  | nil => simp only [tax, owed, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  | cons s h => simp only [tax, owed, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem sum_cons_pi {M : Type*} [AddCommMonoid M] (t : ℕ) (F : (Fin (t + 1) → S) → M) :
    ∑ w, F w = ∑ s, ∑ v : Fin t → S, F (Fin.cons s v) := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype S] in
theorem ofFn_cons {t : ℕ} (s : S) (v : Fin t → S) :
    List.ofFn (Fin.cons s v : Fin (t + 1) → S) = s :: List.ofFn v := by
  rw [List.ofFn_succ]
  simp

/-- **Regrouping by node.** The first-order effect on taxes of a debt
perturbation `Δ`, weighted by `w`, regrouped as a sum over issuing nodes. -/
theorem regroup (w Δ : List S → ℝ) :
    ∑ t ∈ range (E.T + 1), E.β ^ t *
        ∑ v : Fin t → S, E.prob (List.ofFn v) * (w (List.ofFn v) * E.lin Δ (List.ofFn v)) =
      ∑ t ∈ range E.T, E.β ^ t * ∑ v : Fin t → S, E.prob (List.ofFn v) * (Δ (List.ofFn v) *
        (E.β * ∑ s, E.π s * w (s :: List.ofFn v) - w (List.ofFn v) / E.R)) := by
  -- split `lin` into the "owed" part and the "issued" part
  have hsplit : ∀ t (v : Fin t → S), E.lin Δ (List.ofFn v) =
      (match List.ofFn v with
        | [] => 0
        | _ :: h' => Δ h') - if t < E.T then Δ (List.ofFn v) / E.R else 0 := by
    intro t v; simp [lin]
  simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_sub_distrib]
  -- the issued part
  have hiss : ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (w (List.ofFn v) * if t < E.T then Δ (List.ofFn v) / E.R else 0) =
      ∑ t ∈ range E.T, E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (Δ (List.ofFn v) * (w (List.ofFn v) / E.R)) := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : t < E.T := Finset.mem_range.1 ht
    simp only [this, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  -- the owed part
  have hown : ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (w (List.ofFn v) *
          (match List.ofFn v with
            | [] => 0
            | _ :: h' => Δ h')) =
      ∑ t ∈ range E.T, E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (Δ (List.ofFn v) * (E.β * ∑ s, E.π s * w (s :: List.ofFn v))) := by
    rw [Finset.sum_range_succ']
    have h0 : E.β ^ 0 * ∑ v : Fin 0 → S, E.prob (List.ofFn v) * (w (List.ofFn v) *
        (match List.ofFn v with
          | [] => 0
          | _ :: h' => Δ h')) = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sum_cons_pi]
    simp only [ofFn_cons, prob_cons]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ]
    ring
  rw [hiss, hown, ← Finset.sum_sub_distrib]

/-- The directional derivative of `J` along a debt perturbation. -/
theorem hasDerivAt_J {C C' : ℝ → ℝ} (hC : ∀ x, HasDerivAt C (C' x) x) (b Δ : List S → ℝ) :
    HasDerivAt (fun ε : ℝ => E.J C (b + ε • Δ))
      (∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (C' (E.tax b (List.ofFn v)) * E.lin Δ (List.ofFn v))) 0 := by
  unfold J
  simp_rw [tax_add]
  refine HasDerivAt.fun_sum fun t _ => ?_
  refine (HasDerivAt.fun_sum fun v _ => ?_).const_mul _
  have h1 : HasDerivAt (fun ε : ℝ => E.tax b (List.ofFn v) + ε * E.lin Δ (List.ofFn v))
      (E.lin Δ (List.ofFn v)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E.lin Δ (List.ofFn v))).const_add
      (E.tax b (List.ofFn v))
  have h2 := (hC (E.tax b (List.ofFn v) + 0 * E.lin Δ (List.ofFn v))).comp (0 : ℝ) h1
  simp only [zero_mul, add_zero] at h2
  exact h2.const_mul _

/-- Picking out one node from a sum over histories of a given length. -/
theorem sum_ofFn_indicator [DecidableEq S] (t : ℕ) (h₀ : List S) (F : List S → ℝ) :
    ∑ v : Fin t → S, (if List.ofFn v = h₀ then F (List.ofFn v) else 0) =
      if h₀.length = t then F h₀ else 0 := by
  split_ifs with hl
  · subst hl
    rw [Finset.sum_eq_single (fun i => h₀.get i)]
    · simp
    · intro v _ hv
      exact ite_eq_right_iff.2 fun he =>
        absurd (List.ofFn_injective (he.trans (List.ofFn_get h₀).symm)) hv
    · simp
  · refine Finset.sum_eq_zero fun v _ => ite_eq_right_iff.2 fun he => absurd ?_ hl
    rw [← he, List.length_ofFn]

/-- **Necessity of the Euler equation.** -/
theorem isOptimal_euler {C C' : ℝ → ℝ} (hC : ∀ x, HasDerivAt C (C' x) x) {b : List S → ℝ}
    (hopt : E.IsOptimal C b) : E.Euler C' b := by
  classical
  intro h₀ hlen
  set Δ : List S → ℝ := fun h => if h = h₀ then 1 else 0 with hΔ
  have hmin : IsLocalMin (fun ε : ℝ => E.J C (b + ε • Δ)) 0 :=
    Filter.Eventually.of_forall fun ε => by simpa using hopt (b + ε • Δ)
  have hd := hmin.hasDerivAt_eq_zero (E.hasDerivAt_J hC b Δ)
  rw [E.regroup (fun h => C' (E.tax b h)) Δ] at hd
  -- only the node `h₀` contributes
  have hnode : ∀ t ∈ range E.T, E.β ^ t * ∑ v : Fin t → S, E.prob (List.ofFn v) *
      (Δ (List.ofFn v) * (E.β * ∑ s, E.π s * C' (E.tax b (s :: List.ofFn v)) -
        C' (E.tax b (List.ofFn v)) / E.R)) =
      if h₀.length = t then E.β ^ t * (E.prob h₀ *
        (E.β * ∑ s, E.π s * C' (E.tax b (s :: h₀)) - C' (E.tax b h₀) / E.R)) else 0 := by
    intro t _
    have := sum_ofFn_indicator t h₀ (fun h => E.prob h *
      (E.β * ∑ s, E.π s * C' (E.tax b (s :: h)) - C' (E.tax b h) / E.R))
    have e : ∀ v : Fin t → S, E.prob (List.ofFn v) *
        (Δ (List.ofFn v) * (E.β * ∑ s, E.π s * C' (E.tax b (s :: List.ofFn v)) -
          C' (E.tax b (List.ofFn v)) / E.R)) =
        if List.ofFn v = h₀ then E.prob (List.ofFn v) *
          (E.β * ∑ s, E.π s * C' (E.tax b (s :: List.ofFn v)) -
            C' (E.tax b (List.ofFn v)) / E.R) else 0 := by
      intro v; simp only [hΔ]; split_ifs <;> ring
    simp_rw [e, this]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hnode, Finset.sum_ite_eq (range E.T) h₀.length,
    ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.2 hlen))] at hd
  have hp := E.prob_pos h₀
  have hb := pow_pos E.hβ h₀.length
  have hR := E.hR
  have key : E.β * ∑ s, E.π s * C' (E.tax b (s :: h₀)) - C' (E.tax b h₀) / E.R = 0 := by
    rcases mul_eq_zero.1 hd with h | h
    · exact absurd h hb.ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hp.ne'
      · exact h
  field_simp at key
  linarith

/-- **Sufficiency of the Euler equation** for a convex cost. -/
theorem euler_isOptimal {C C' : ℝ → ℝ}
    (hconv : ∀ x y, C x + C' x * (y - x) ≤ C y) {b : List S → ℝ} (heul : E.Euler C' b) :
    E.IsOptimal C b := by
  intro b'
  set Δ := b' - b
  have hb' : b' = b + (1 : ℝ) • Δ := by simp [Δ]
  have hlin : ∀ h, E.tax b' h = E.tax b h + E.lin Δ h := fun h => by
    rw [hb', tax_add, one_mul]
  -- the linear term vanishes by the Euler equation
  have hzero : ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
      E.prob (List.ofFn v) * (C' (E.tax b (List.ofFn v)) * E.lin Δ (List.ofFn v)) = 0 := by
    rw [E.regroup (fun h => C' (E.tax b h)) Δ]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htT := Finset.mem_range.1 ht
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
    have he := heul (List.ofFn v) (by rw [List.length_ofFn]; exact htT)
    have hR := E.hR
    have : E.β * ∑ s, E.π s * C' (E.tax b (s :: List.ofFn v)) -
        C' (E.tax b (List.ofFn v)) / E.R = 0 := by
      rw [he]; field_simp; ring
    rw [this]; ring
  unfold J
  have hge : ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * C (E.tax b (List.ofFn v)) +
      ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * (C' (E.tax b (List.ofFn v)) * E.lin Δ (List.ofFn v)) ≤
      ∑ t ∈ range (E.T + 1), E.β ^ t * ∑ v : Fin t → S,
        E.prob (List.ofFn v) * C (E.tax b' (List.ofFn v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_)
      (pow_nonneg E.hβ.le t)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (E.prob_pos _).le
    have := hconv (E.tax b (List.ofFn v)) (E.tax b' (List.ofFn v))
    rw [hlin] at this ⊢
    linarith
  linarith

/-- **Optimality iff the Euler equation at every node** (convex cost). -/
theorem isOptimal_iff {C C' : ℝ → ℝ} (hC : ∀ x, HasDerivAt C (C' x) x)
    (hconv : ∀ x y, C x + C' x * (y - x) ≤ C y) (b : List S → ℝ) :
    E.IsOptimal C b ↔ E.Euler C' b :=
  ⟨E.isOptimal_euler hC, E.euler_isOptimal hconv⟩

theorem quad_hasDerivAt (κ : ℝ) (x : ℝ) : HasDerivAt (fun y => κ * y ^ 2) (2 * κ * x) x := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 x).const_mul κ)

theorem quad_convex {κ : ℝ} (hκ : 0 ≤ κ) (x y : ℝ) :
    κ * x ^ 2 + 2 * κ * x * (y - x) ≤ κ * y ^ 2 := by
  nlinarith [mul_nonneg hκ (sq_nonneg (y - x))]

/-- **Martingale taxes**: with quadratic cost `κ τ²` and `β R = 1`, optimal
tax revenue is a martingale. -/
theorem martingale_quad {κ : ℝ} (hκ : 0 < κ) (hβR : E.β * E.R = 1) {b : List S → ℝ}
    (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (h : List S) (hlen : h.length < E.T) :
    E.tax b h = ∑ s, E.π s * E.tax b (s :: h) := by
  have he := E.isOptimal_euler (fun x => quad_hasDerivAt κ x) hopt h hlen
  rw [hβR, one_mul] at he
  have : 2 * κ * E.tax b h = 2 * κ * ∑ s, E.π s * E.tax b (s :: h) := by
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  exact mul_left_cancel₀ (by positivity) this

/-- **Expected taxes are constant**: if taxes are a martingale, the expected
tax at every date `t ≤ T` equals the date-0 tax. -/
theorem expected_tax {b : List S → ℝ}
    (hmart : ∀ h : List S, h.length < E.T → E.tax b h = ∑ s, E.π s * E.tax b (s :: h))
    (t : ℕ) (ht : t ≤ E.T) :
    ∑ v : Fin t → S, E.prob (List.ofFn v) * E.tax b (List.ofFn v) = E.tax b [] := by
  induction t with
  | zero => simp [prob_nil]
  | succ t ih =>
    rw [sum_cons_pi, ← ih (Nat.le_of_succ_le ht), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hmart (List.ofFn v) (by rw [List.length_ofFn]; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ofFn_cons, prob_cons]
    ring

/-- **Expected taxes are constant along an optimal policy** (quadratic cost,
`β R = 1`). -/
theorem expected_tax_of_optimal {κ : ℝ} (hκ : 0 < κ) (hβR : E.β * E.R = 1)
    {b : List S → ℝ} (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (t : ℕ) (ht : t ≤ E.T) :
    ∑ v : Fin t → S, E.prob (List.ofFn v) * E.tax b (List.ofFn v) = E.tax b [] :=
  E.expected_tax (E.martingale_quad hκ hβR hopt) t ht

/-- **Tax smoothing without uncertainty**: with a single state, optimal
quadratic-cost taxes with `β R = 1` are constant over time. -/
theorem deterministic_constant [Unique S] {κ : ℝ} (hκ : 0 < κ) (hβR : E.β * E.R = 1)
    {b : List S → ℝ} (hopt : E.IsOptimal (fun x => κ * x ^ 2) b) (t : ℕ) (ht : t ≤ E.T) :
    E.tax b (List.replicate t default) = E.tax b [] := by
  have hπ1 : E.π default = 1 := by
    have := E.hπsum
    rwa [Fintype.sum_unique] at this
  have := E.expected_tax (E.martingale_quad hκ hβR hopt) t ht
  rw [Fintype.sum_unique] at this
  have hv : List.ofFn (default : Fin t → S) = List.replicate t default := by
    apply List.ext_get <;> simp
  have hp : E.prob (List.replicate t default) = 1 := by
    simp [prob, hπ1]
  rw [hv, hp, one_mul] at this
  exact this

end Env

/-- Three periods (`T = 2`), no uncertainty, `β = R = 1`, initial debt `1`,
no spending. -/
def smoothEnv : Env Unit :=
  { T := 2, β := 1, R := 1, b₀ := 1, π := fun _ => 1, g := fun _ => 0,
    hβ := one_pos, hR := one_pos, hπ := fun _ => one_pos, hπsum := by simp }

/-- Issue `2/3` at date 0 and `1/3` at date 1. -/
def smoothDebt : List Unit → ℝ
  | [] => 2 / 3
  | _ => 1 / 3

/-- **Non-vacuity, tax smoothing**: the policy taxing `1/3` every period is
optimal. -/
theorem example_smoothing :
    smoothEnv.IsOptimal (fun x => x ^ 2) smoothDebt ∧
      ∀ h : List Unit, h.length ≤ 2 → smoothEnv.tax smoothDebt h = 1 / 3 := by
  have htax : ∀ h : List Unit, h.length ≤ 2 → smoothEnv.tax smoothDebt h = 1 / 3 := by
    intro h hl
    match h, hl with
    | [], _ => norm_num [Env.tax, Env.owed, smoothEnv, smoothDebt]
    | [_], _ => norm_num [Env.tax, Env.owed, smoothEnv, smoothDebt]
    | [_, _], _ => norm_num [Env.tax, Env.owed, smoothEnv, smoothDebt]
  refine ⟨?_, htax⟩
  refine smoothEnv.euler_isOptimal (C' := fun x => 2 * 1 * x)
    (fun x y => by simpa using Env.quad_convex zero_le_one x y) fun h hl => ?_
  have hl' : h.length < 2 := hl
  simp only [Fintype.sum_unique]
  rw [htax h hl'.le, htax (default :: h) (by simp; omega)]
  norm_num [smoothEnv]

/-- Two periods (`T = 1`), `β = R = 1`, no initial debt, no spending today;
tomorrow spending is `0` or `2` with probability `1/2` each. -/
def shockEnv : Env Bool :=
  { T := 1, β := 1, R := 1, b₀ := 0, π := fun _ => 1 / 2,
    g := fun h => if h = [true] then 2 else 0,
    hβ := one_pos, hR := one_pos, hπ := fun _ => by norm_num,
    hπsum := by norm_num [Fintype.sum_bool] }

/-- Save (lend) `1/2` today: debt `−1/2`. -/
def shockDebt : List Bool → ℝ := fun _ => -(1 / 2)

/-- **Non-vacuity with risk**: lending `1/2` today, so taxing `1/2` today and
`3/2` or `−1/2` (a subsidy) tomorrow, is optimal; the tax is a martingale but
not constant. -/
theorem example_stochastic :
    shockEnv.IsOptimal (fun x => x ^ 2) shockDebt ∧
      shockEnv.tax shockDebt [] = 1 / 2 ∧ shockEnv.tax shockDebt [true] = 3 / 2 ∧
      shockEnv.tax shockDebt [false] = -(1 / 2) := by
  have h0 : shockEnv.tax shockDebt [] = 1 / 2 := by
    norm_num [Env.tax, Env.owed, shockEnv, shockDebt]
  have h1 : shockEnv.tax shockDebt [true] = 3 / 2 := by
    norm_num [Env.tax, Env.owed, shockEnv, shockDebt]
  have h2 : shockEnv.tax shockDebt [false] = -(1 / 2) := by
    norm_num [Env.tax, Env.owed, shockEnv, shockDebt]
  refine ⟨?_, h0, h1, h2⟩
  refine shockEnv.euler_isOptimal (C' := fun x => 2 * 1 * x)
    (fun x y => by simpa using Env.quad_convex zero_le_one x y) fun h hl => ?_
  have hnil : h = [] := List.eq_nil_of_length_eq_zero (by simpa [shockEnv] using hl)
  subst hnil
  rw [Fintype.sum_bool, h0, h1, h2]
  norm_num [shockEnv]

end AMSSTree
end Econ
