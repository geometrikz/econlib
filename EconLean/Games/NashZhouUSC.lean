/-
# Supermodular games on chains with upper semicontinuous payoffs

Zhou (1994), *The set of Nash equilibria of a supermodular game is a complete lattice*, GEB;
Vives (1990); Milgrom and Roberts (1990). `Games/NashTarski.lean` and `Games/NashZhou.lean` take
as hypotheses that best responses exist (`HasGreatestBR`, `HasSubcompleteBR`), which they derive
only for finite strategy sets. Here every player's strategy set is a complete chain (for
instance `[0, 1]`) with its order topology, and the hypothesis is upper semicontinuity in the own
strategy (on a chain this is Zhou's order upper semicontinuity). Zhou's theorem allows general
complete lattices and is stated for supermodular games; this is its ordinal (Milgrom–Shannon)
form restricted to products of chains. Off chains (e.g. each player choosing a point of
`[0, 1]²`) upper semicontinuity alone does not give subcomplete best responses: the maximizers
`(1, 0)` and `(0, 1)` of minus the distance to them have the non-maximizer `(1, 1)` as join.

* `hasSubcompleteBR_of_usc`: if each player's payoff is upper semicontinuous in the own strategy,
  best-response sets are nonempty and closed, hence contain the suprema and infima of their
  nonempty subsets.
* `nash_complete_of_usc` (**Zhou's theorem on chains**): with single crossing in (own strategy;
  others' strategies) and upper semicontinuity, a pure Nash equilibrium exists, there are a
  greatest and a least one, and every set of equilibria has a least upper bound and a greatest
  lower bound among equilibria. (On a chain quasisupermodularity in the own strategy is
  automatic.)
* `usc_witness`, `compGame_isNash_iff`: a game on `[0, 1]²` meeting all hypotheses whose
  equilibria are the diagonal.
* `compGame_extremal`: the main theorem instantiated on the witness.
* `no_bestResponse_witness`, `jumpGame_not_usc`, `jumpGame_no_nash`: without upper
  semicontinuity best responses and equilibria need not exist.
-/
module

public import EconLean.Games.NashZhou
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

open Function

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLinearOrder (S i)]
  [∀ i, TopologicalSpace (S i)] [∀ i, OrderTopology (S i)]

omit [∀ i, CompleteLinearOrder (S i)] [∀ i, TopologicalSpace (S i)]
  [∀ i, OrderTopology (S i)] in
/-- Best responses are the maximizers of the own payoff. -/
theorem isBestResponse_iff_ownPayoff (u : I → (∀ j, S j) → ℝ) (i : I) (s : ∀ j, S j)
    (a : S i) : IsBestResponse u i s a ↔ ∀ b, ownPayoff u i b s ≤ ownPayoff u i a s :=
  Iff.rfl

/-- **Upper semicontinuity gives subcomplete best responses**: on complete chains with the order
topology, if each payoff is upper semicontinuous in the own strategy, every best-response set is
nonempty and contains the supremum and infimum of each nonempty subset. -/
theorem hasSubcompleteBR_of_usc {u : I → (∀ j, S j) → ℝ}
    (hu : ∀ i s, UpperSemicontinuous fun a => ownPayoff u i a s) : HasSubcompleteBR u := by
  intro i s
  obtain ⟨a₀, -, hmax⟩ := ((hu i s).upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  have hBR : {a | IsBestResponse u i s a} = (fun a => ownPayoff u i a s) ⁻¹' Set.Ici
      (ownPayoff u i a₀ s) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, isBestResponse_iff_ownPayoff]
    exact ⟨fun h => h a₀, fun h b => (hmax (Set.mem_univ b)).trans h⟩
  have hclosed : IsClosed {a | IsBestResponse u i s a} := by
    rw [hBR]; exact (hu i s).isClosed_preimage _
  refine ⟨⟨a₀, fun b => hmax (Set.mem_univ b)⟩, fun A hA hsub => ⟨?_, ?_⟩⟩
  · exact closure_minimal hsub hclosed (sSup_mem_closure hA)
  · exact closure_minimal hsub hclosed (sInf_mem_closure hA)

/-- **Zhou's theorem on chains with upper semicontinuous payoffs**: under single crossing in
(own strategy; others' strategies) and upper semicontinuity in the own strategy, a greatest and a
least pure Nash equilibrium exist, and every set `E` of equilibria has a least upper bound and a
greatest lower bound within the equilibria. -/
theorem nash_complete_of_usc {u : I → (∀ j, S j) → ℝ}
    (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hu : ∀ i s, UpperSemicontinuous fun a => ownPayoff u i a s) :
    (∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x) ∧
      (∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y) ∧
      ∀ E : Set (∀ j, S j), (∀ e ∈ E, IsNash u e) →
        (∃ z, IsLeast {s | IsNash u s ∧ s ∈ upperBounds E} z) ∧
          ∃ z, IsGreatest {s | IsNash u s ∧ s ∈ lowerBounds E} z := by
  have hq : ∀ i, QuasiSupermodular (ownPayoff u i) := fun i => quasiSupermodular_of_linearOrder _
  have hsc := hasSubcompleteBR_of_usc hu
  exact ⟨exists_greatest_nash hq hs (hasGreatestBR_of_subcomplete hsc),
    exists_least_nash hq hs (hasLeastBR_of_subcomplete hsc),
    fun E hE => ⟨nash_isLeast_upperBounds_complete hq hs hsc E hE,
      nash_isGreatest_lowerBounds_complete hq hs hsc E hE⟩⟩

/-! ### Witnesses on `[0, 1]` -/

/-- The other player in a two-player game. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> decide

/-- A game of **strategic complements** on `[0, 1]²`: `u_i(s) = s_i s_{−i} − s_i² / 2`; each
player's best response is to match the other. -/
noncomputable def compGame (i : Fin 2) (s : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  (s i : ℝ) * (s (oth i) : ℝ) - (s i : ℝ) ^ 2 / 2

theorem compGame_own (i : Fin 2) (a : Set.Icc (0 : ℝ) 1) (s : Fin 2 → Set.Icc (0 : ℝ) 1) :
    ownPayoff compGame i a s = (a : ℝ) * (s (oth i) : ℝ) - (a : ℝ) ^ 2 / 2 := by
  simp [ownPayoff, compGame, update_of_ne (oth_ne i)]

/-- The witness meets every hypothesis of `nash_complete_of_usc`, with infinite strategy sets. -/
theorem usc_witness :
    (∀ i, SingleCrossingOn (ownPayoff compGame i)) ∧
      ∀ i s, UpperSemicontinuous fun a => ownPayoff compGame i a s := by
  refine ⟨fun i => (singleCrossingOn_iff _).2 (singleCrossing_of_increasingDiff
    fun x x' hx t t' ht => ?_), fun i s => ?_⟩
  · simp only [compGame_own]
    have hx' : (x : ℝ) ≤ x' := hx
    have ht' : (t (oth i) : ℝ) ≤ t' (oth i) := ht (oth i)
    nlinarith
  · simp only [compGame_own]
    exact (((continuous_subtype_val.mul continuous_const).sub
      ((continuous_subtype_val.pow 2).div_const 2))).upperSemicontinuous

/-- In the witness the **equilibria form the diagonal** `s₀ = s₁`, an infinite complete
lattice with greatest element `(1, 1)` and least element `(0, 0)`. -/
theorem compGame_isNash_iff (s : Fin 2 → Set.Icc (0 : ℝ) 1) :
    IsNash compGame s ↔ (s 0 : ℝ) = s 1 := by
  rw [isNash_iff_bestResponse]
  have key : ∀ i, IsBestResponse compGame i s (s i) ↔ (s i : ℝ) = s (oth i) := fun i => by
    rw [isBestResponse_iff_ownPayoff]
    simp only [compGame_own]
    constructor
    · intro h
      have := h (s (oth i))
      nlinarith [sq_nonneg ((s i : ℝ) - s (oth i))]
    · intro h b
      rw [h]
      nlinarith [sq_nonneg ((b : ℝ) - s (oth i))]
  constructor
  · intro h
    exact (key 0).1 (h 0)
  · intro h i
    rw [key]
    fin_cases i
    · exact h
    · exact h.symm

/-- A one-player game on `[0, 1]` whose payoff is `a` for `a < 1` and `0` at `a = 1`. -/
noncomputable def jumpGame (_ : Fin 1) (s : Fin 1 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if (s 0 : ℝ) < 1 then (s 0 : ℝ) else 0

/-- In `jumpGame` no strategy is a best response. -/
theorem jumpGame_no_bestResponse (s : Fin 1 → Set.Icc (0 : ℝ) 1) (a : Set.Icc (0 : ℝ) 1) :
    ¬ IsBestResponse jumpGame 0 s a := by
  intro ha
  simp only [IsBestResponse, jumpGame, update_self] at ha
  by_cases h1 : (a : ℝ) < 1
  · have := ha ⟨((a : ℝ) + 1) / 2, by linarith [a.2.1], by linarith⟩
    simp only [h1, ite_true, show ((a : ℝ) + 1) / 2 < 1 by linarith] at this
    linarith
  · have := ha ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [h1, ite_false] at this
    norm_num at this

/-- **Upper semicontinuity is needed**: in `jumpGame` no best response exists, so
`HasSubcompleteBR` fails. -/
theorem no_bestResponse_witness : ¬ HasSubcompleteBR jumpGame := fun h => by
  obtain ⟨⟨a, ha⟩, -⟩ := h 0 (fun _ => ⟨0, by norm_num, by norm_num⟩)
  exact jumpGame_no_bestResponse _ a ha

/-- The payoff of `jumpGame` is **not upper semicontinuous** in the own strategy (by
`hasSubcompleteBR_of_usc`); single crossing holds trivially with one player. -/
theorem jumpGame_not_usc :
    ¬ ∀ i s, UpperSemicontinuous fun a => ownPayoff jumpGame i a s :=
  fun h => no_bestResponse_witness (hasSubcompleteBR_of_usc h)

/-- `jumpGame` has **no pure Nash equilibrium**, so the conclusion of `nash_complete_of_usc`
fails without upper semicontinuity. -/
theorem jumpGame_no_nash (s : Fin 1 → Set.Icc (0 : ℝ) 1) : ¬ IsNash jumpGame s := fun h =>
  jumpGame_no_bestResponse s (s 0) ((isNash_iff_bestResponse jumpGame s).1 h 0)

/-- The main theorem applies to `compGame` (all instances on `[0, 1]` resolve); its greatest and
least equilibria are `(1, 1)` and `(0, 0)`. -/
theorem compGame_extremal :
    IsNash compGame (fun _ => ⊤) ∧ IsNash compGame (fun _ => ⊥) ∧
      (∃ x, IsNash compGame x ∧ ∀ y, IsNash compGame y → y ≤ x) := by
  refine ⟨(compGame_isNash_iff _).2 rfl, (compGame_isNash_iff _).2 rfl,
    (nash_complete_of_usc usc_witness.1 usc_witness.2).1⟩

end Econ
