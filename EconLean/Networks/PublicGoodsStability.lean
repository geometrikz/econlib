/-
# Public goods in networks: stable specialized equilibria (Bramoullé–Kranton)

References. Y. Bramoullé and R. Kranton (2007), "Public Goods in Networks",
*Journal of Economic Theory* 135(1) (stability under best-response dynamics);
M. O. Jackson (2008), *Social and Economic Networks*, §9.5 (cited
descriptively; result numbers not checked against the text).

**Setting.** As in `PublicGoods.lean`: agents on a graph `G`, efforts are
perfect substitutes across neighbours, and the best response to neighbours'
total effort `sᵢ` is `max 0 (e − sᵢ)` (`isNash_iff`). The **best-response
dynamics** is `x ↦ br x` with `br x i = max 0 (e − sᵢ(x))`. A profile `x` is
**stable** (`IsStable`) if there is `ρ > 0` such that from every nonnegative
profile within `ρ` of `x` in every coordinate, the dynamics converge to `x`
(attraction only, as in BK's definition; no separate "stay close" clause). `br`
is the best-response map under the single-peakedness assumption of
`PublicGoods.lean`.

**Results.**
* `stable_of_two`: a specialized profile (effort `e` on an independent set
  `S`, `0` elsewhere) in which every non-specialist has at least two specialist
  neighbours is stable; in fact the dynamics return to it exactly after two
  rounds (`br_br_eq`).
* `pair_not_stable`: the condition matters. With two linked agents, the
  specialized profile `(e, 0)` (the non-specialist has one specialist
  neighbour) is not stable: arbitrarily close to it lie other equilibria
  `(e − δ, δ)`, fixed by the dynamics.

Not formalized: BK's full characterization (only specialized profiles with
this property are stable; non-specialized equilibria are unstable).
-/
module

public import EconLean.Networks.PublicGoods
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

namespace Econ

namespace PublicGoodsNetwork

open Finset Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One round of best responses. -/
def br (e : ℝ) (x : V → ℝ) : V → ℝ := fun i => max 0 (e - nbrSum G x i)

/-- Stability under best-response dynamics against small nonnegative perturbations. -/
def IsStable (e : ℝ) (x : V → ℝ) : Prop :=
  ∃ ρ > 0, ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i, |y i - x i| ≤ ρ) →
    Tendsto (fun t => (br G e)^[t] y) atTop (𝓝 x)

variable {G}

/-- If off `S` the profile is `0` and on `S` it is at least `e / 2`, one round of best
responses gives the specialized profile. -/
theorem br_eq_spec {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card)
    {z : V → ℝ} (hz0 : ∀ j ∉ S, z j = 0) (hzS : ∀ i ∈ S, e / 2 ≤ z i)
    (hnn : ∀ i, 0 ≤ z i) : br G e z = spec e S := by
  funext i
  unfold br spec
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have : nbrSum G z i = 0 := by
      unfold nbrSum
      refine sum_eq_zero fun k hk => hz0 k fun hkS => ?_
      exact hind i hi k hkS ((SimpleGraph.mem_neighborFinset _ _ _).1 hk)
    rw [this, sub_zero, max_eq_right he.le]
  · simp only [hi, ↓reduceIte]
    have hsub : ((G.neighborFinset i).filter (· ∈ S)) ⊆ G.neighborFinset i :=
      filter_subset _ _
    have hge : ∑ k ∈ (G.neighborFinset i).filter (· ∈ S), z k ≤ nbrSum G z i :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k
    have hlow : (((G.neighborFinset i).filter (· ∈ S)).card : ℝ) * (e / 2) ≤
        ∑ k ∈ (G.neighborFinset i).filter (· ∈ S), z k := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun k hk => hzS k (mem_filter.1 hk).2
    have hc : (2 : ℝ) ≤ ((G.neighborFinset i).filter (· ∈ S)).card := by
      exact_mod_cast h2 i hi
    have : e ≤ nbrSum G z i := by nlinarith
    exact max_eq_left (by linarith)

/-- **Two rounds** of best responses from a small nonnegative perturbation return
exactly to the specialized profile. -/
theorem br_br_eq {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card)
    {y : V → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hρ : ∀ i, |y i - spec e S i| ≤ e / (2 * (Fintype.card V + 1))) :
    br G e (br G e y) = spec e S := by
  set ρ := e / (2 * (Fintype.card V + 1)) with hρdef
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hρ0 : 0 < ρ := by positivity
  have hρV : (Fintype.card V : ℝ) * ρ ≤ e / 2 := by
    rw [hρdef, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ2 : ρ ≤ e / 2 := by
    rw [hρdef]
    apply div_le_div_of_nonneg_left he.le (by norm_num)
    linarith
  -- after one round: zero off `S`, at least `e/2` on `S`
  have hy0 : ∀ k ∉ S, y k ≤ ρ := fun k hk => by
    have := (abs_le.1 (hρ k)).2
    simp only [spec, hk, ↓reduceIte, sub_zero] at this
    exact this
  have hyS : ∀ k ∈ S, e - ρ ≤ y k := fun k hk => by
    have := (abs_le.1 (hρ k)).1
    simp only [spec, hk, ↓reduceIte] at this
    linarith
  apply br_eq_spec he hind h2
  · intro j hj
    unfold br
    apply max_eq_left
    have hsub : ((G.neighborFinset j).filter (· ∈ S)) ⊆ G.neighborFinset j :=
      filter_subset _ _
    have hge : ∑ k ∈ (G.neighborFinset j).filter (· ∈ S), y k ≤ nbrSum G y j :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hy k
    have hlow : (((G.neighborFinset j).filter (· ∈ S)).card : ℝ) * (e - ρ) ≤
        ∑ k ∈ (G.neighborFinset j).filter (· ∈ S), y k := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun k hk => hyS k (mem_filter.1 hk).2
    have hc : (2 : ℝ) ≤ ((G.neighborFinset j).filter (· ∈ S)).card := by
      exact_mod_cast h2 j hj
    nlinarith
  · intro i hi
    unfold br
    refine le_trans ?_ (le_max_right _ _)
    have hup : nbrSum G y i ≤ (Fintype.card V : ℝ) * ρ := by
      unfold nbrSum
      calc ∑ k ∈ G.neighborFinset i, y k ≤ ∑ _k ∈ G.neighborFinset i, ρ :=
            sum_le_sum fun k hk => hy0 k fun hkS =>
              hind i hi k hkS ((SimpleGraph.mem_neighborFinset _ _ _).1 hk)
        _ = (G.neighborFinset i).card * ρ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Fintype.card V * ρ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hρ0.le
    linarith
  · intro i
    exact le_max_left _ _

/-- **Bramoullé–Kranton stability (sufficiency)**: a specialized profile on an independent
set in which every non-specialist has at least two specialist neighbours is stable. -/
theorem stable_of_two {e : ℝ} (he : 0 < e) {S : Finset V}
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j)
    (h2 : ∀ j ∉ S, 2 ≤ ((G.neighborFinset j).filter (· ∈ S)).card) :
    IsStable G e (spec e S) := by
  have hfix : br G e (spec e S) = spec e S := by
    apply br_eq_spec he hind h2
    · intro j hj; simp [spec, hj]
    · intro i hi; simp only [spec, hi, ↓reduceIte]; linarith
    · intro i; unfold spec; split_ifs <;> linarith
  refine ⟨e / (2 * (Fintype.card V + 1)), by positivity, fun y hy hρ => ?_⟩
  have key := br_br_eq he hind h2 hy hρ
  apply tendsto_atTop_of_eventually_const (i₀ := 2)
  intro t ht
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction s with
  | zero => simpa [Function.iterate_succ_apply'] using key
  | succ s ih =>
    rw [show 2 + (s + 1) = (2 + s) + 1 by omega, Function.iterate_succ_apply',
      ih (by omega), hfix]

/-- **Two linked agents**: the specialized profile `(e, 0)` is not stable, since the
equilibria `(e − δ, δ)` lie arbitrarily close to it. -/
theorem pair_not_stable {e : ℝ} (he : 0 < e) :
    ¬ IsStable (⊤ : SimpleGraph (Fin 2)) e (spec e {0}) := by
  rintro ⟨ρ, hρ, h⟩
  set δ := min ρ e / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ ≤ ρ := by have := min_le_left ρ e; linarith
  have hδe : δ < e := by have := min_le_right ρ e; linarith
  let y : Fin 2 → ℝ := ![e - δ, δ]
  have hnbr : ∀ x : Fin 2 → ℝ, nbrSum (⊤ : SimpleGraph (Fin 2)) x 0 = x 1 ∧
      nbrSum (⊤ : SimpleGraph (Fin 2)) x 1 = x 0 := by
    intro x
    constructor <;> simp [nbrSum, SimpleGraph.neighborFinset_eq_filter, Fin.sum_univ_two,
      Finset.sum_filter]
  have h0 : br (⊤ : SimpleGraph (Fin 2)) e y 0 = y 0 := by
    show max 0 (e - nbrSum ⊤ y 0) = y 0
    rw [(hnbr y).1]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]
  have h1 : br (⊤ : SimpleGraph (Fin 2)) e y 1 = y 1 := by
    show max 0 (e - nbrSum ⊤ y 1) = y 1
    rw [(hnbr y).2]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [max_eq_right (by linarith)]
    ring
  have hfix : br (⊤ : SimpleGraph (Fin 2)) e y = y := by
    funext i
    fin_cases i
    exacts [h0, h1]
  have hconst : ∀ t, (br (⊤ : SimpleGraph (Fin 2)) e)^[t] y = y := fun t =>
    Function.iterate_fixed hfix t
  have hT := h y (fun i => by fin_cases i <;> simp [y] <;> linarith) (fun i => by
    fin_cases i <;> simp [y, spec] <;> rw [abs_le] <;> constructor <;> linarith)
  simp only [hconst] at hT
  have := congrFun (tendsto_nhds_unique tendsto_const_nhds hT) 1
  simp [y, spec] at this
  linarith

end PublicGoodsNetwork

end Econ
