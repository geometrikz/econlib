/-
# The perils of Taylor rules: the zero lower bound and the liquidity trap

Benhabib, Schmitt-Grohé and Uribe (2001), "The Perils of Taylor Rules",
JET; Benhabib, Schmitt-Grohé and Uribe (2002), "Avoiding Liquidity Traps",
JPE; Woodford, *Interest and Prices*, ch. 2.

**Setting.** Discrete time, flexible prices, a constant real rate `r > 0`.
The Fisher equation (consumption Euler equation under perfect foresight)
is `i_t = r + π_{t+1}`. The central bank follows an active Taylor rule
truncated at the zero lower bound,
`i(π) = max(0, r + π* + φ (π − π*))`, with `φ > 1` and target `π* > −r`.
A perfect-foresight equilibrium is an inflation path `π_t` with
`r + π_{t+1} = i(π_t)` for all `t` (`IsEqPath`).

**Results.**
* `steady_iff`: there are exactly two steady states, the target `π*` and
  the **liquidity trap** `π = −r` with `i = 0` (`rule_trap`).
* `isEqPath_iff`: equilibrium paths are the orbits `π_{t+1} = f(π_t)`,
  `f(π) = i(π) − r`; every initial `π₀` gives one (`exists_path`).
* `hits_trap`, `tendsto_trap`: every equilibrium starting below the
  target reaches the liquidity trap in finite time (because the rule is
  kinked at zero) and stays there; `indeterminacy`: for every `π₀ < π*`
  there is an equilibrium starting at `π₀` that converges to the trap, so
  the trap attracts a continuum of equilibria (one per initial value).
* `diverge_above`: every equilibrium starting above the target diverges,
  `π_t − π* = φ^t (π₀ − π*)`.
* `local_determinacy`: there is `ε > 0` such that the only equilibrium
  staying within `ε` of `π*` is the steady state; `target_unique`: the
  only equilibrium converging to `π*` sits there. The Taylor principle
  delivers local determinacy at `π*` but not global determinacy.

**Deviations.** `IsEqPath` is a **reduced-form** perfect-foresight
equilibrium: the log-linear Fisher equation plus the rule, with no
money-demand block, no household transversality condition and no fiscal
regime (BSGU close the model with a Ricardian fiscal policy). Which
explosive paths survive those extra conditions is not formalized. Flexible
prices and a constant real rate (the endowment version of the argument);
the sticky-price and continuous-time versions are not formalized. The rule
is piecewise linear with a kink at zero, whereas BSGU use a smooth rule
with `i > 0` everywhere; with the kink the trap is reached in finite time
rather than asymptotically. Net rates are linear and inflation is not
bounded below (`π ≤ −1` is formally allowed).
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

noncomputable section

namespace Econ
namespace TaylorPerils

open Filter Topology

structure Params where
  r : ℝ
  φ : ℝ
  πs : ℝ
  hr : 0 < r
  hφ : 1 < φ
  hπ : -r < πs

namespace Params
variable (P : Params)

/-- The Taylor rule truncated at zero. -/
def rule (π : ℝ) : ℝ := max 0 (P.r + P.πs + P.φ * (π - P.πs))

/-- The equilibrium map `π_{t+1} = f(π_t)`. -/
def f (π : ℝ) : ℝ := P.rule π - P.r

/-- A steady state. -/
def IsSteady (π : ℝ) : Prop := P.r + π = P.rule π

/-- A perfect-foresight equilibrium inflation path. -/
def IsEqPath (p : ℕ → ℝ) : Prop := ∀ t, P.r + p (t + 1) = P.rule (p t)

theorem rule_trap : P.rule (-P.r) = 0 := by
  unfold rule
  apply max_eq_left
  nlinarith [P.hφ, P.hπ]

theorem rule_target : P.rule P.πs = P.r + P.πs := by
  unfold rule; rw [sub_self, mul_zero, add_zero]; exact max_eq_right (by linarith [P.hπ])

/-- **Exactly two steady states**: the target and the liquidity trap. -/
theorem steady_iff (π : ℝ) : P.IsSteady π ↔ π = P.πs ∨ π = -P.r := by
  unfold IsSteady
  constructor
  · intro h
    unfold rule at h
    rcases le_total 0 (P.r + P.πs + P.φ * (π - P.πs)) with hc | hc
    · rw [max_eq_right hc] at h
      left
      have : (P.φ - 1) * (π - P.πs) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by linarith [P.hφ])
      linarith
    · rw [max_eq_left hc] at h; right; linarith
  · rintro (rfl | rfl)
    · rw [P.rule_target]
    · rw [P.rule_trap]; ring

theorem isEqPath_iff (p : ℕ → ℝ) : P.IsEqPath p ↔ ∀ t, p (t + 1) = P.f (p t) := by
  unfold IsEqPath f
  exact forall_congr' fun t => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Every initial inflation rate starts an equilibrium path. -/
theorem exists_path (π0 : ℝ) : ∃ p, P.IsEqPath p ∧ p 0 = π0 :=
  ⟨fun t => P.f^[t] π0, (P.isEqPath_iff _).2 fun _ => Function.iterate_succ_apply' _ _ _, rfl⟩

theorem f_ge (π : ℝ) : -P.r ≤ P.f π := by unfold f rule; linarith [le_max_left 0 (P.r + P.πs + P.φ * (π - P.πs))]

theorem f_lt_of_lt {π : ℝ} (h : π < P.πs) : P.f π < P.πs := by
  unfold f rule
  have : P.φ * (π - P.πs) < 0 := mul_neg_of_pos_of_neg (by linarith [P.hφ]) (by linarith)
  rcases le_total 0 (P.r + P.πs + P.φ * (π - P.πs)) with hc | hc
  · rw [max_eq_right hc]; linarith
  · rw [max_eq_left hc]; linarith [P.hπ]

theorem f_le_self {π : ℝ} (h1 : -P.r ≤ π) (h : π < P.πs) : P.f π ≤ π := by
  unfold f rule
  have : P.φ * (π - P.πs) ≤ π - P.πs := by nlinarith [P.hφ]
  rcases le_total 0 (P.r + P.πs + P.φ * (π - P.πs)) with hc | hc
  · rw [max_eq_right hc]; linarith
  · rw [max_eq_left hc]; linarith

theorem continuous_f : Continuous P.f := by unfold f rule; fun_prop

/-- **Paths below the target fall into the liquidity trap.** -/
theorem tendsto_trap {p : ℕ → ℝ} (hp : P.IsEqPath p) (h0 : p 0 < P.πs) :
    Tendsto p atTop (𝓝 (-P.r)) := by
  rw [P.isEqPath_iff] at hp
  have hlt : ∀ t, p t < P.πs := by
    intro t; induction t with
    | zero => exact h0
    | succ n ih => rw [hp n]; exact P.f_lt_of_lt ih
  have hge : ∀ t, -P.r ≤ p (t + 1) := fun t => by rw [hp t]; exact P.f_ge _
  set q : ℕ → ℝ := fun t => p (t + 1)
  have hanti : Antitone q := by
    apply antitone_nat_of_succ_le
    intro n
    show p (n + 1 + 1) ≤ p (n + 1)
    rw [hp (n + 1)]; exact P.f_le_self (hge n) (hlt _)
  have hbdd : BddBelow (Set.range q) := ⟨-P.r, by rintro _ ⟨t, rfl⟩; exact hge t⟩
  have hq := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, q t
  have hL1 : -P.r ≤ L := le_ciInf hge
  have hL2 : L < P.πs := lt_of_le_of_lt (ciInf_le hbdd 0) (hlt 1)
  -- the limit is a fixed point of `f`
  have hfq : Tendsto (fun t => q (t + 1)) atTop (𝓝 (P.f L)) := by
    have : (fun t => q (t + 1)) = P.f ∘ q := by funext t; exact hp (t + 1)
    rw [this]; exact (P.continuous_f.tendsto L).comp hq
  have hfix : P.f L = L := tendsto_nhds_unique hfq ((tendsto_add_atTop_iff_nat 1).2 hq)
  have hs : P.IsSteady L := by unfold IsSteady; unfold f at hfix; linarith
  have hLr : L = -P.r := ((P.steady_iff L).1 hs).resolve_left (by linarith)
  rw [← hLr]
  exact (tendsto_add_atTop_iff_nat 1).1 hq

theorem f_trap : P.f (-P.r) = -P.r := by unfold f; rw [P.rule_trap]; ring

/-- **The trap is reached in finite time** from below the target, and the
economy stays there. -/
theorem hits_trap {p : ℕ → ℝ} (hp : P.IsEqPath p) (h0 : p 0 < P.πs) :
    ∃ T, ∀ t, T ≤ t → p t = -P.r := by
  rw [P.isEqPath_iff] at hp
  have hφ0 : (0 : ℝ) < P.φ := by linarith [P.hφ]
  have hreach : ∃ T, p T = -P.r := by
    by_contra hno
    push Not at hno
    have hlin : ∀ t, p (t + 1) - P.πs = P.φ * (p t - P.πs) := by
      intro t
      have hne := hno (t + 1)
      rw [hp t] at hne ⊢
      unfold f rule at hne ⊢
      rcases le_total 0 (P.r + P.πs + P.φ * (p t - P.πs)) with hc | hc
      · rw [max_eq_right hc]; ring
      · rw [max_eq_left hc] at hne; exact absurd (by ring) hne
    have hcl : ∀ t, p t - P.πs = P.φ ^ t * (p 0 - P.πs) := by
      intro t; induction t with
      | zero => simp
      | succ n ih => rw [hlin n, ih, pow_succ]; ring
    have hgap : 0 < P.πs - p 0 := by linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((P.r + P.πs) / (P.πs - p 0)) P.hφ
    have hge := P.f_ge (p n)
    rw [← hp n] at hge
    have h1 := hcl (n + 1)
    have hpn : P.φ ^ n ≤ P.φ ^ (n + 1) := pow_le_pow_right₀ P.hφ.le (Nat.le_succ n)
    have : P.r + P.πs < P.φ ^ (n + 1) * (P.πs - p 0) := by
      rw [div_lt_iff₀ hgap] at hn; nlinarith
    nlinarith
  obtain ⟨T, hT⟩ := hreach
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ n _ ih => rw [hp n, ih, P.f_trap]

/-- **Indeterminacy**: a continuum of equilibria converge to the trap. -/
theorem indeterminacy (π0 : ℝ) (h : π0 < P.πs) :
    ∃ p, P.IsEqPath p ∧ p 0 = π0 ∧ Tendsto p atTop (𝓝 (-P.r)) := by
  obtain ⟨p, hp, h0⟩ := P.exists_path π0
  exact ⟨p, hp, h0, P.tendsto_trap hp (h0 ▸ h)⟩

/-- **Paths above the target explode**: `π_t − π* = φ^t (π₀ − π*)`. -/
theorem diverge_above {p : ℕ → ℝ} (hp : P.IsEqPath p) (h0 : P.πs ≤ p 0) :
    (∀ t, p t - P.πs = P.φ ^ t * (p 0 - P.πs)) ∧
      (P.πs < p 0 → Tendsto p atTop atTop) := by
  rw [P.isEqPath_iff] at hp
  have key : ∀ t, p t - P.πs = P.φ ^ t * (p 0 - P.πs) := by
    intro t; induction t with
    | zero => simp
    | succ n ih =>
      have hn : P.πs ≤ p n := by
        have := pow_pos (by linarith [P.hφ] : (0 : ℝ) < P.φ) n
        nlinarith
      rw [hp n]; unfold f rule
      rw [max_eq_right (by nlinarith [P.hφ, P.hπ])]
      rw [pow_succ, mul_comm (P.φ ^ n) P.φ, mul_assoc, ← ih]; ring
  refine ⟨key, fun hlt => ?_⟩
  have hpow : Tendsto (fun t : ℕ => P.φ ^ t * (p 0 - P.πs)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt P.hφ).atTop_mul_const (by linarith)
  have : p = fun t => P.φ ^ t * (p 0 - P.πs) + P.πs := by
    funext t; linarith [key t]
  rw [this]; exact tendsto_atTop_add_const_right _ _ hpow

/-- **Local determinacy at the target** (canonical form): near `π*` the
only equilibrium that stays near `π*` is the steady state. -/
theorem local_determinacy : ∃ ε > 0, ∀ p, P.IsEqPath p →
    (∀ t, |p t - P.πs| < ε) → ∀ t, p t = P.πs := by
  refine ⟨P.r + P.πs, by linarith [P.hπ], fun p hp hb => ?_⟩
  have h0 : p 0 = P.πs := by
    rcases lt_trichotomy (p 0) P.πs with h | h | h
    · obtain ⟨T, hT⟩ := P.hits_trap hp h
      have := hb T; rw [hT T le_rfl] at this
      rw [show -P.r - P.πs = -(P.r + P.πs) by ring, abs_neg,
        abs_of_pos (by linarith [P.hπ])] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · obtain ⟨t, ht⟩ := (((P.diverge_above hp h.le).2 h).eventually_gt_atTop
        (P.πs + (P.r + P.πs))).exists
      have := hb t
      rw [abs_of_pos (by linarith [P.hπ])] at this; linarith
  intro t
  have := (P.diverge_above hp h0.ge).1 t
  rw [h0, sub_self, mul_zero] at this; linarith

/-- **Convergence to the target**: the only equilibrium converging to
`π*` is the one that starts (and stays) there. -/
theorem target_unique {p : ℕ → ℝ} (hp : P.IsEqPath p) (hc : Tendsto p atTop (𝓝 P.πs)) :
    ∀ t, p t = P.πs := by
  have h0 : p 0 = P.πs := by
    rcases lt_trichotomy (p 0) P.πs with h | h | h
    · have := tendsto_nhds_unique hc (P.tendsto_trap hp h); linarith [P.hπ]
    · exact h
    · exact absurd hc (not_tendsto_nhds_of_tendsto_atTop ((P.diverge_above hp h.le).2 h) _)
  intro t
  have := (P.diverge_above hp h0.ge).1 t
  rw [h0, sub_self, mul_zero] at this; linarith

end Params
end TaylorPerils
end Econ

end
