/-
# Granovetter's threshold model: when does everybody join?

Reference. M. Granovetter (1978), "Threshold Models of Collective Behavior",
*American Journal of Sociology* 83(6) (cited descriptively; result numbers not checked).

**Setting.** As in `Behavioral/GranovetterThreshold.lean`: agent `i` joins once at least
`θ i` agents have joined, `F θ r = #{i | θ i ≤ r}`, and the participation path starts from
nobody. `outcome θ` is the path after `|I|` rounds, which is the least fixed point of
`F θ` (`Granovetter.equilibrium`).

**Results.**
* `outcome_le_card`: the outcome is at most the population size.
* `outcome_anti`: comparative statics: lowering every threshold weakly raises the
  outcome.
* `outcome_eq_card_iff` (a formal version of Granovetter's informal observation that
  the cumulative threshold curve must stay above the diagonal): everybody joins iff
  `r < F θ r` for every `r < |I|`, i.e. for every head-count short of the whole
  population, more agents than that are willing to join.
* `outcome_eq_zero_iff`: nobody joins iff there is no instigator (`θ i > 0` for all `i`).
* Helpers: `outcome_fix`, `outcome_le`, `F_anti`, `path_anti`.

Thresholds are head-counts, not population shares (an agent with `θ i ≥ |I|` never
joins), and results count participants; who joins is `{i | θ i ≤ outcome θ}`.
-/
module

public import EconLean.Behavioral.GranovetterThreshold

@[expose] public section

namespace Econ

namespace Granovetter

open Finset

variable {I : Type*} [Fintype I]

/-- The equilibrium number of participants. -/
def outcome (θ : I → ℕ) : ℕ := path θ (Fintype.card I)

theorem outcome_fix (θ : I → ℕ) : F θ (outcome θ) = outcome θ := (equilibrium θ).1

theorem outcome_le (θ : I → ℕ) {m : ℕ} (hm : F θ m ≤ m) : outcome θ ≤ m :=
  (equilibrium θ).2 m hm

theorem outcome_le_card (θ : I → ℕ) : outcome θ ≤ Fintype.card I :=
  outcome_le θ (F_le_card θ _)

theorem F_anti {θ θ' : I → ℕ} (h : ∀ i, θ' i ≤ θ i) (r : ℕ) : F θ r ≤ F θ' r := by
  unfold F
  exact card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

theorem path_anti {θ θ' : I → ℕ} (h : ∀ i, θ' i ≤ θ i) (t : ℕ) : path θ t ≤ path θ' t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (F_mono θ ih).trans (F_anti h _)

/-- **Comparative statics.** Lower thresholds give weakly more participation. -/
theorem outcome_anti {θ θ' : I → ℕ} (h : ∀ i, θ' i ≤ θ i) : outcome θ ≤ outcome θ' :=
  path_anti h _

/-- **Everybody joins iff the threshold curve stays above the diagonal**: for every
head-count `r` short of the whole population, more than `r` agents are willing to join
at `r`. -/
theorem outcome_eq_card_iff (θ : I → ℕ) :
    outcome θ = Fintype.card I ↔ ∀ r < Fintype.card I, r < F θ r := by
  constructor
  · intro h r hr
    by_contra hle
    have := outcome_le θ (not_lt.mp hle)
    omega
  · intro h
    by_contra hne
    have hlt : outcome θ < Fintype.card I := lt_of_le_of_ne (outcome_le_card θ) hne
    have := h _ hlt
    rw [outcome_fix] at this
    exact lt_irrefl _ this

/-- Nobody joins iff nobody has threshold `0`. -/
theorem outcome_eq_zero_iff (θ : I → ℕ) : outcome θ = 0 ↔ ∀ i, 0 < θ i := by
  have hF0 : F θ 0 = 0 ↔ ∀ i, 0 < θ i := by
    unfold F
    rw [card_eq_zero, filter_eq_empty_iff]
    simp [Nat.pos_iff_ne_zero]
  constructor
  · intro h
    rw [← hF0]
    have := outcome_fix θ
    rw [h] at this
    exact this
  · intro h
    exact Nat.le_zero.mp (outcome_le θ (hF0.mpr h).le)

end Granovetter

end Econ
