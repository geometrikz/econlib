/-
# Large-game approximation with merely continuous costs

Extends `MFG/NPlayer` (PLAN.md §7.2, bridge B2) from Lipschitz to merely
continuous congestion and terminal costs. Huang–Malhamé–Caines (2006);
Carmona–Delarue, *Probabilistic Theory of Mean Field Games* II (2018), ch. 6.

**Result.** `isEpsNash_eventually`: if `(α, m)` is a mean field equilibrium
and each `F t` (`t < T`) and `G` is continuous on the simplex, then for every
`ε > 0` there is `N₀` such that in every `N`-player game with `N ≥ N₀`, all
players using `α` is an `ε`-Nash equilibrium (deviations to Markov policies of
the player's own state, as in `MFG/NPlayer`). No rate is claimed. (This
supersedes the remark in `MFG/NPlayer` that the continuous case is not
formalized.) The game argument of `abs_iidMean_sub_le_of_continuousOn` only
names the simplex `distSet`.

**Proof.** `abs_iidMean_sub_le_of_continuousOn`: by continuity at `m` and
boundedness on the compact simplex, `|E F(emp) - F(m)| ≤ η + C / n` (split on
whether `Σₓ (emp x - m x)² < δ²`, and use Chebyshev's inequality with the
weak law of large numbers `iidMean_sqDist_le`). Then argue as in
`isEpsNash_of_isEquilibrium`.
-/
module

public import EconLean.Macro.MFG.NPlayer
public import EconLean.Macro.MFG.Existence

@[expose] public section

universe u

namespace Econ

namespace MFG

open Finset

section IID

variable {X : Type*} [Fintype X] [DecidableEq X] {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Mean-field approximation for continuous costs.** If `μ ↦ F μ x` is
continuous on the simplex, then for each `η > 0` there is `C ≥ 0` with
`|E F(emp) x - F m x| ≤ η + C / n` for `n` i.i.d. draws from `m`, whatever the
population. -/
theorem abs_iidMean_sub_le_of_continuousOn (g : Game X) {m : X → ℝ} (hm : IsDist m)
    {F : (X → ℝ) → X → ℝ} (x : X) (hF : ContinuousOn (fun μ => F μ x) g.distSet)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Type u) [Fintype Q] [DecidableEq Q], 0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => F (emp z) x) - F m x| ≤ η + C / Fintype.card Q := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hF m hm η hη
  obtain ⟨B, hB⟩ := g.isCompact_distSet.exists_bound_of_continuousOn hF
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB m hm)
  refine ⟨2 * B / δ ^ 2, by positivity, fun Q _ _ hQ => ?_⟩
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
  have hpt : ∀ z : Q → X, |F (emp z) x - F m x| ≤
      η + 2 * B / δ ^ 2 * ∑ y, (emp z y - m y) ^ 2 := fun z => by
    set S := ∑ y, (emp z y - m y) ^ 2
    have hS : 0 ≤ S := sum_nonneg fun y _ => sq_nonneg _
    by_cases hlt : S < δ ^ 2
    · have hd : dist (emp z) m < δ := by
        rw [dist_pi_lt_iff hδ]
        intro y
        rw [Real.dist_eq]
        have h1 : (emp z y - m y) ^ 2 ≤ S :=
          single_le_sum (f := fun y => (emp z y - m y) ^ 2) (fun y _ => sq_nonneg _) (mem_univ y)
        have h2 : |emp z y - m y| ≤ Real.sqrt S := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
        have h3 : Real.sqrt S < δ := by
          rw [Real.sqrt_lt' hδ]; exact hlt
        linarith
      have := hcont (emp z) (emp_isDist z hQ) hd
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * B / δ ^ 2 * S := by positivity
      linarith
    · rw [not_lt] at hlt
      have h1 : |F (emp z) x - F m x| ≤ 2 * B := by
        have a1 := hB (emp z) (emp_isDist z hQ)
        have a2 := hB m hm
        rw [Real.norm_eq_abs] at a1 a2
        calc _ ≤ |F (emp z) x| + |F m x| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have h2 : 2 * B ≤ 2 * B / δ ^ 2 * S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hlt (by positivity)
      linarith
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
  refine habs.trans ((iidMean_mono hm hpt).trans ?_)
  have h1 := iidMean_mul_const (Q := Q) m η (fun _ => 1)
  rw [iidMean_one hm, mul_one] at h1
  rw [iidMean_add, iidMean_mul_const, h1]
  have h2 := iidMean_sqDist_le (Q := Q) hm hQ
  have : 2 * B / δ ^ 2 * iidMean m (fun z : Q → X => ∑ y, (emp z y - m y) ^ 2) ≤
      2 * B / δ ^ 2 * (1 / Fintype.card Q) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [mul_one_div] at this
  linarith

end IID

namespace Game

variable {X : Type*} [Fintype X] [DecidableEq X] (g : Game X)

/-- **Mean field equilibria are approximate equilibria of all large games, for
continuous costs.** If `(α, m)` is a mean field equilibrium and each `F t`
(`t < T`) and `G` is continuous on the simplex, then for every `ε > 0` there is
`N₀` such that in every game with `N ≥ N₀` players, all players using `α` is an
`ε`-Nash equilibrium (against deviations to Markov policies of the player's own
state). -/
theorem isEpsNash_eventually {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : Type u) [Fintype P] [DecidableEq P], N₀ ≤ Fintype.card P →
      g.IsEpsNash (fun _ : P => α) ε := by
  classical
  set η := ε / (4 * (g.T + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hmd : ∀ t ≤ g.T, IsDist (m t) := fun t ht => by
    rw [h.consistent t ht]; exact g.flow_isDist h.admissible t
  have hCF : ∀ t, t < g.T → ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Type u) [Fintype Q] [DecidableEq Q],
      0 < Fintype.card Q →
        |iidMean (m t) (fun z : Q → X => g.F t (emp z) x) - g.F t (m t) x| ≤
          η + C / Fintype.card Q := fun t ht x =>
    abs_iidMean_sub_le_of_continuousOn g (hmd t ht.le) x
      ((continuous_apply x).comp_continuousOn (hF t ht)) hη
  have hCG : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Type u) [Fintype Q] [DecidableEq Q],
      0 < Fintype.card Q →
        |iidMean (m g.T) (fun z : Q → X => g.G (emp z) x) - g.G (m g.T) x| ≤
          η + C / Fintype.card Q := fun x =>
    abs_iidMean_sub_le_of_continuousOn g (hmd g.T le_rfl) x
      ((continuous_apply x).comp_continuousOn hG) hη
  choose CF hCF0 hCF using hCF
  choose CG hCG0 hCG using hCG
  set CF' : ℕ → X → ℝ := fun t x => if ht : t < g.T then CF t ht x else 0
  set C := ∑ t ∈ range g.T, ∑ x, CF' t x + ∑ x, CG x
  have hCF'0 : ∀ t x, 0 ≤ CF' t x := fun t x => by
    simp only [CF']; split_ifs with ht
    · exact hCF0 t ht x
    · exact le_rfl
  have hCFle : ∀ t (ht : t < g.T) x, CF t ht x ≤ C := fun t ht x => by
    have e : CF t ht x = CF' t x := by simp only [CF', ht, ↓reduceDIte]
    rw [e]
    have h1 : CF' t x ≤ ∑ y, CF' t y := single_le_sum (fun y _ => hCF'0 t y) (mem_univ x)
    have h2 : ∑ y, CF' t y ≤ ∑ s ∈ range g.T, ∑ y, CF' s y :=
      single_le_sum (f := fun s => ∑ y, CF' s y) (fun s _ => sum_nonneg fun y _ => hCF'0 s y)
        (mem_range.2 ht)
    have h3 : 0 ≤ ∑ y, CG y := sum_nonneg fun y _ => hCG0 y
    linarith
  have hCGle : ∀ x, CG x ≤ C := fun x => by
    have h1 : CG x ≤ ∑ y, CG y := single_le_sum (fun y _ => hCG0 y) (mem_univ x)
    have h3 : 0 ≤ ∑ s ∈ range g.T, ∑ y, CF' s y :=
      sum_nonneg fun s _ => sum_nonneg fun y _ => hCF'0 s y
    linarith
  refine ⟨⌈C / η⌉₊ + 2, fun P _ _ hP i β hβ => ?_⟩
  have hP1 : (1 : ℝ) < Fintype.card P := by
    have : (2 : ℕ) ≤ Fintype.card P := le_trans (by omega) hP
    exact_mod_cast this
  have hcard := card_others i
  have hn : 0 < Fintype.card {j // j ≠ i} := by
    have : (0 : ℝ) < Fintype.card {j // j ≠ i} := by rw [hcard]; linarith
    exact_mod_cast this
  have hnR : (0 : ℝ) < Fintype.card {j // j ≠ i} := by exact_mod_cast hn
  -- the population is large enough that `C / n ≤ η`
  have hlarge : C / Fintype.card {j // j ≠ i} ≤ η := by
    rw [div_le_iff₀ hnR, hcard]
    have h1 : (⌈C / η⌉₊ : ℝ) + 2 ≤ Fintype.card P := by exact_mod_cast hP
    have h2 : C / η ≤ ⌈C / η⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h2
    nlinarith
  set δ := η + η
  set Fb : ℕ → X → ℝ := fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X =>
    g.F t (emp z) x
  set Gb : X → ℝ := fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x
  have hFb : ∀ t < g.T, ∀ x, |Fb t x - g.F t (m t) x| ≤ δ := fun t ht x => by
    show |iidMean (g.flow α t) (fun z : {j // j ≠ i} → X => g.F t (emp z) x) - _| ≤ _
    rw [← h.consistent t ht.le]
    refine (hCF t ht x {j // j ≠ i} hn).trans ?_
    have := (div_le_div_of_nonneg_right (hCFle t ht x) hnR.le).trans hlarge
    linarith
  have hGb : ∀ x, |Gb x - g.G (m g.T) x| ≤ δ := fun x => by
    show |iidMean (g.flow α g.T) (fun z : {j // j ≠ i} → X => g.G (emp z) x) - _| ≤ _
    rw [← h.consistent g.T le_rfl]
    refine (hCG x {j // j ≠ i} hn).trans ?_
    have := (div_le_div_of_nonneg_right (hCGle x) hnR.le).trans hlarge
    linarith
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
  have hT : 0 ≤ (g.T : ℝ) := Nat.cast_nonneg _
  have hε' : 2 * ((g.T + 1) * δ) = ε := by
    simp only [δ, η]; field_simp; ring
  linarith [d1.2, d2.1]

end Game

end MFG

end Econ
