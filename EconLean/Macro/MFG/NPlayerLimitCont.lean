/-
# Limits of N-player equilibria with merely continuous costs

Extends `Macro/MFG/NPlayerLimit` from Lipschitz to merely continuous
congestion and terminal costs, as `Macro/MFG/NPlayerCont` does for the
forward direction. Cf. Lacker (2016, PTRF) and Carmona–Delarue (2018, vol. II
ch. 6) for the continuous-time theory; the finite-state discrete-time model
follows Gomes–Mohr–Souza (2010). Continuity is assumed on the simplex `g.distSet`,
which is by definition `{μ | IsDist μ}`.

**Results.**
* `abs_iidMean_sub_le_uniform`: for `F` continuous on the simplex and
  `η > 0` there is one constant `C` with `|E F(emp) x - F m x| ≤ η + C / n`
  for **every** distribution `m` (by uniform continuity on the compact
  simplex; `abs_iidMean_sub_le_of_continuousOn` fixes `m` first).
* `cost_le_of_isEpsNash_of_bound`: the finite-`N` converse with an abstract
  bound `δ` on the gap between expected and mean field costs.
* `cost_le_of_isEpsNash_cont`: for every `η > 0` there is `C`, depending
  only on the game and `η`, such that for every player set with `N ≥ 2`
  players, a symmetric `ε`-Nash policy is optimal
  against its own flow up to `ε + 2 (T + 1) (η + C / (N - 1))`.
* `isEquilibrium_of_tendsto_cont`: the limit theorem of
  `Macro/MFG/NPlayerLimit` (every limit point of symmetric `ε n`-Nash
  equilibria with `|P n| → ∞`, `ε n → 0`, truncated after `T`, is a mean
  field equilibrium) with
  `F`, `G` only continuous on distributions; `exists_isEquilibrium_of_isEpsNash_cont`:
  such limit points exist.

**Scope.** As in `Macro/MFG/NPlayerLimit`: symmetric profiles with
independent transitions, deviations to Markov policies of the deviator's own
state, `L t x` continuous on distributions. No rate is claimed.
-/
module

public import EconLean.Macro.MFG.NPlayerLimit

@[expose] public section

universe u

namespace Econ

namespace MFG

open Finset Filter Topology

section IID

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Uniform mean-field approximation for continuous costs.** If
`μ ↦ F μ x` is continuous on the simplex, then for each `η > 0` there is a
single `C ≥ 0` with `|E F(emp) x - F m x| ≤ η + C / n` for `n` i.i.d. draws
from **any** distribution `m`. -/
theorem abs_iidMean_sub_le_uniform (g : Game X) {F : (X → ℝ) → X → ℝ} (x : X)
    (hF : ContinuousOn (fun μ => F μ x) g.distSet) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : X → ℝ, IsDist m → ∀ (Q : Type u) [Fintype Q] [DecidableEq Q],
      0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => F (emp z) x) - F m x| ≤ η + C / Fintype.card Q := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.1
    (g.isCompact_distSet.uniformContinuousOn_of_continuous hF) η hη
  obtain ⟨B, hB⟩ := g.isCompact_distSet.exists_bound_of_continuousOn hF
  have hB0 : 0 ≤ B := by
    have hd : IsDist (fun y : X => if y = x then (1 : ℝ) else 0) :=
      ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩
    exact (norm_nonneg _).trans (hB _ hd)
  refine ⟨2 * B / δ ^ 2, by positivity, fun m hm Q _ _ hQ => ?_⟩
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
      have := hcont (emp z) (emp_isDist z hQ) m hm hd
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

/-- **Finite-`N` converse with an abstract approximation bound.** If the
profile in which every player uses the admissible `α` is an `ε`-Nash
equilibrium of the `N`-player game (`N ≥ 2`), and for every player the
expected congestion and terminal costs under i.i.d. draws of the other
players' states from the flow of `α` are within `δ` of the mean field costs,
then `α` is optimal against its own flow up to `ε + 2 (T + 1) δ`. -/
theorem cost_le_of_isEpsNash_of_bound {P : Type*} [Fintype P] [DecidableEq P]
    (hP : 1 < Fintype.card P) {α : Policy X} (hα : α.Admissible) {ε : ℝ}
    (hN : g.IsEpsNash (fun _ : P => α) ε) {δ : ℝ}
    (hFb : ∀ i : P, ∀ t < g.T, ∀ x, |iidMean (g.flow α t)
      (fun z : {j // j ≠ i} → X => g.F t (emp z) x) - g.F t (g.flow α t) x| ≤ δ)
    (hGb : ∀ i : P, ∀ x, |iidMean (g.flow α g.T)
      (fun z : {j // j ≠ i} → X => g.G (emp z) x) - g.G (g.flow α g.T) x| ≤ δ)
    {β : Policy X} (hβ : β.Admissible) :
    g.cost α (g.flow α) ≤ g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * δ) := by
  obtain ⟨i⟩ : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have e1 : g.costN (fun _ : P => α) i = g.costAgainst α
      (fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X => g.F t (emp z) x)
      (fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x) :=
    g.costN_eq_costAgainst hα (fun _ _ => rfl)
  have e2 : g.costN (Function.update (fun _ : P => α) i β) i = g.costAgainst β
      (fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X => g.F t (emp z) x)
      (fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x) := by
    rw [g.costN_eq_costAgainst hα (fun j hj => Function.update_of_ne hj _ _),
      Function.update_self]
  have hnash := hN i β hβ
  rw [e1, e2] at hnash
  rw [g.cost_eq_costAgainst, g.cost_eq_costAgainst]
  have d1 := g.abs_costAgainst_sub_le hα (hFb i) (hGb i)
  have d2 := g.abs_costAgainst_sub_le hβ (hFb i) (hGb i)
  rw [abs_le] at d1 d2
  linarith [d1.1, d2.2]

/-- Uniform approximation constants for all dates and states at once. -/
theorem exists_uniform_bound (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Type u) [Fintype Q] [DecidableEq Q], 0 < Fintype.card Q →
      ∀ m : X → ℝ, IsDist m →
        (∀ t < g.T, ∀ x, |iidMean m (fun z : Q → X => g.F t (emp z) x) - g.F t m x| ≤
          η + C / Fintype.card Q) ∧
        (∀ x, |iidMean m (fun z : Q → X => g.G (emp z) x) - g.G m x| ≤
          η + C / Fintype.card Q) := by
  have hFx : ∀ t x, ∃ C : ℝ, 0 ≤ C ∧ (t < g.T → ∀ m : X → ℝ, IsDist m →
      ∀ (Q : Type u) [Fintype Q] [DecidableEq Q], 0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => g.F t (emp z) x) - g.F t m x| ≤
        η + C / Fintype.card Q) := fun t x => by
    by_cases ht : t < g.T
    · obtain ⟨C, hC, h⟩ := abs_iidMean_sub_le_uniform.{u} g (F := g.F t) x
        ((continuous_apply x).comp_continuousOn (hF t ht)) hη
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h ht⟩
  have hGx : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : X → ℝ, IsDist m →
      ∀ (Q : Type u) [Fintype Q] [DecidableEq Q], 0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => g.G (emp z) x) - g.G m x| ≤ η + C / Fintype.card Q :=
    fun x => abs_iidMean_sub_le_uniform.{u} g (F := g.G) x
      ((continuous_apply x).comp_continuousOn hG) hη
  choose CF hCF0 hCF using hFx
  choose CG hCG0 hCG using hGx
  set C := ∑ t ∈ range g.T, ∑ x, CF t x + ∑ x, CG x
  have hFle : ∀ t < g.T, ∀ x, CF t x ≤ C := fun t ht x => by
    have h1 : CF t x ≤ ∑ x, CF t x :=
      single_le_sum (f := fun x => CF t x) (fun x _ => hCF0 t x) (mem_univ x)
    have h2 : ∑ x, CF t x ≤ ∑ t ∈ range g.T, ∑ x, CF t x :=
      single_le_sum (f := fun t => ∑ x, CF t x)
        (fun t _ => sum_nonneg fun x _ => hCF0 t x) (mem_range.2 ht)
    have h3 : 0 ≤ ∑ x, CG x := sum_nonneg fun x _ => hCG0 x
    linarith
  have hGle : ∀ x, CG x ≤ C := fun x => by
    have h1 : CG x ≤ ∑ x, CG x :=
      single_le_sum (f := fun x => CG x) (fun x _ => hCG0 x) (mem_univ x)
    have h3 : 0 ≤ ∑ t ∈ range g.T, ∑ x, CF t x :=
      sum_nonneg fun t _ => sum_nonneg fun x _ => hCF0 t x
    linarith
  have hC0 : 0 ≤ C := add_nonneg (sum_nonneg fun t _ => sum_nonneg fun x _ => hCF0 t x)
    (sum_nonneg fun x _ => hCG0 x)
  refine ⟨C, hC0, fun Q _ _ hQ m hm => ⟨fun t ht x => ?_, fun x => ?_⟩⟩
  · have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
    refine (hCF t x ht m hm Q hQ).trans ?_
    gcongr
    exact hFle t ht x
  · have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ
    refine (hCG x m hm Q hQ).trans ?_
    gcongr
    exact hGle x

/-- **Finite-`N` converse for continuous costs.** For every `η > 0` there is
`C ≥ 0`, depending only on the game `g` and `η`, such that for every finite
player set `P` with `N = |P| ≥ 2`, if the profile in which
every player uses the admissible `α` is `ε`-Nash, then `α` is optimal against
its own flow up to `ε + 2 (T + 1) (η + C / (N - 1))`. -/
theorem cost_le_of_isEpsNash_cont (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type u) [Fintype P] [DecidableEq P], 1 < Fintype.card P →
      ∀ {α : Policy X}, α.Admissible → ∀ {ε : ℝ}, g.IsEpsNash (fun _ : P => α) ε →
      ∀ {β : Policy X}, β.Admissible →
        g.cost α (g.flow α) ≤
          g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * (η + C / (Fintype.card P - 1))) := by
  obtain ⟨C, hC0, hC⟩ := g.exists_uniform_bound.{u} hF hG hη
  refine ⟨C, hC0, fun P _ _ hP α hα ε hN β hβ => ?_⟩
  refine g.cost_le_of_isEpsNash_of_bound hP hα hN (fun i t ht x => ?_) (fun i x => ?_) hβ
  · have hn : 0 < Fintype.card {j // j ≠ i} := by
      have h1 := card_others i
      have : (0 : ℝ) < Fintype.card {j // j ≠ i} := by
        rw [h1]; have : (1 : ℝ) < Fintype.card P := by exact_mod_cast hP
        linarith
      exact_mod_cast this
    have := ((hC {j // j ≠ i} hn (g.flow α t) (g.flow_isDist hα t)).1 t ht x)
    rwa [card_others] at this
  · have hn : 0 < Fintype.card {j // j ≠ i} := by
      have h1 := card_others i
      have : (0 : ℝ) < Fintype.card {j // j ≠ i} := by
        rw [h1]; have : (1 : ℝ) < Fintype.card P := by exact_mod_cast hP
        linarith
      exact_mod_cast this
    have := ((hC {j // j ≠ i} hn (g.flow α g.T) (g.flow_isDist hα g.T)).2 x)
    rwa [card_others] at this

omit [DecidableEq X] in
/-- Continuous costs are continuous along converging flows. -/
theorem tendsto_of_continuousOn {H : (X → ℝ) → X → ℝ} (hH : ContinuousOn H g.distSet)
    {μ : ℕ → X → ℝ} {ν : X → ℝ} (hμ : ∀ n, IsDist (μ n)) (hν : IsDist ν)
    (hlim : ∀ y, Tendsto (fun n => μ n y) atTop (𝓝 (ν y))) (x : X) :
    Tendsto (fun n => H (μ n) x) atTop (𝓝 (H ν x)) := by
  have h1 : Tendsto μ atTop (𝓝[g.distSet] ν) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 hlim, Eventually.of_forall hμ⟩
  exact ((continuous_apply x).continuousAt.tendsto.comp ((hH ν hν).tendsto.comp h1))

/-- Core of the continuous limit theorem, for policies converging at every
date. -/
theorem isEquilibrium_of_tendsto_all_cont {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) := by
  have ha := admissible_of_tendsto hα hlim
  refine ⟨ha, fun _ _ => rfl, fun β hβ => ?_⟩
  have hfl := g.tendsto_flow hlim
  have hmd : ∀ n t, IsDist (g.flow (α n) t) := fun n => g.flow_isDist (hα n)
  have hF : ∀ t < g.T, ∀ x, Tendsto (fun n => g.F t (g.flow (α n) t) x) atTop
      (𝓝 (g.F t (g.flow a t) x)) := fun t ht x =>
    g.tendsto_of_continuousOn (hFc t ht) (fun n => hmd n t) (g.flow_isDist ha t) (hfl t) x
  have hG : ∀ x, Tendsto (fun n => g.G (g.flow (α n) g.T) x) atTop
      (𝓝 (g.G (g.flow a g.T) x)) := fun x =>
    g.tendsto_of_continuousOn hGc (fun n => hmd n g.T) (g.flow_isDist ha g.T) (hfl g.T) x
  have hl : Tendsto (fun n => g.cost (α n) (g.flow (α n))) atTop (𝓝 (g.cost a (g.flow a))) := by
    simp_rw [g.cost_eq_costAgainst]
    exact g.tendsto_costAgainst hα hlim hL hF hG
  have hr0 : Tendsto (fun n => g.cost β (g.flow (α n))) atTop (𝓝 (g.cost β (g.flow a))) := by
    simp_rw [g.cost_eq_costAgainst]
    exact g.tendsto_costAgainst (fun _ => hβ) (fun _ _ _ => tendsto_const_nhds) hL hF hG
  have hcard : Tendsto (fun n => ((Fintype.card (P n) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hP
  refine le_of_forall_pos_le_add fun e he => ?_
  have hT : (0 : ℝ) < 2 * (g.T + 1) := by positivity
  set η := e / (2 * (g.T + 1))
  have hη : 0 < η := div_pos he hT
  obtain ⟨C, -, hC⟩ := g.cost_le_of_isEpsNash_cont.{u} hFc hGc hη
  have he' : Tendsto (fun n => 2 * ((g.T + 1) * (η + C / ((Fintype.card (P n) : ℝ) - 1))))
      atTop (𝓝 (2 * ((g.T + 1) * (η + 0)))) := by
    have h1 : Tendsto (fun n => (Fintype.card (P n) : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) hcard |>.congr fun n => by ring
    exact ((tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds h1)).const_mul _).const_mul _
  have hr : Tendsto (fun n => g.cost β (g.flow (α n)) + ε n +
      2 * ((g.T + 1) * (η + C / ((Fintype.card (P n) : ℝ) - 1)))) atTop
      (𝓝 (g.cost β (g.flow a) + 0 + 2 * ((g.T + 1) * (η + 0)))) :=
    (hr0.add hε).add he'
  have hev : ∀ᶠ n in atTop, 1 < Fintype.card (P n) := hP.eventually_gt_atTop 1
  have := le_of_tendsto_of_tendsto hl hr (hev.mono fun n hn => hC (P n) hn (hα n) (hN n) hβ)
  have e2 : 2 * ((g.T + 1) * (η + 0)) = e := by
    simp only [add_zero, η]; field_simp
  rw [e2, add_zero] at this
  exact this

/-- Changing the common policy after the horizon preserves `ε`-Nash. -/
theorem isEpsNash_congr {P : Type*} [Fintype P] [DecidableEq P] {α α' : Policy X}
    (hagree : ∀ t < g.T, α' t = α t) {ε : ℝ} (hN : g.IsEpsNash (fun _ : P => α) ε) :
    g.IsEpsNash (fun _ : P => α') ε := by
  intro i β hβ
  have hc : ∀ (pol pol' : P → Policy X), (∀ k, ∀ t < g.T, pol k t = pol' k t) →
      g.costN pol i = g.costN pol' i := by
    intro pol pol' hp
    have hfl : ∀ k, ∀ t ≤ g.T, g.flow (pol k) t = g.flow (pol' k) t :=
      fun k => g.flow_congr (hp k)
    have hlaw : ∀ t ≤ g.T, g.profLaw pol t = g.profLaw pol' t := fun t ht => by
      funext y; unfold profLaw; exact prod_congr rfl fun k _ => by rw [hfl k t ht]
    unfold costN
    rw [hlaw g.T le_rfl]
    congr 1
    exact sum_congr rfl fun t ht => by
      rw [hlaw t (mem_range.1 ht).le, hp i t (mem_range.1 ht)]
  rw [hc (fun _ => α') (fun _ => α) (fun _ t ht => hagree t ht),
    hc (Function.update (fun _ => α') i β) (Function.update (fun _ => α) i β)
      (fun k t ht => by
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, hagree t ht])]
  exact hN i β hβ

/-- **Limits of `N`-player equilibria are mean field equilibria, for
continuous costs.** As `isEquilibrium_of_tendsto` in `Macro/MFG/NPlayerLimit`,
with `F` and `G` only continuous on distributions: if `|P n| → ∞`, the
symmetric profiles `α n` are `ε n`-Nash with `ε n → 0`, `α n t → a t` at every
date `t < T`, and each `L t x` is continuous on distributions, then
`trunc a` with its flow is a mean field equilibrium. -/
theorem isEquilibrium_of_tendsto_cont {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium (g.trunc a) (g.flow (g.trunc a)) := by
  set α' : ℕ → Policy X := fun n => g.trunc (α n)
  have hα' : ∀ n, (α' n).Admissible := fun n => g.trunc_admissible fun t _ x => hα n t x
  have hlim' : ∀ t x y, Tendsto (fun n => α' n t x y) atTop (𝓝 (g.trunc a t x y)) := by
    intro t x y
    by_cases ht : t < g.T
    · simp only [α', trunc, ht, ite_true]; exact hlim t ht x y
    · simp only [α', trunc, ht, ite_false]; exact tendsto_const_nhds
  exact g.isEquilibrium_of_tendsto_all_cont hP hα' hε
    (fun n => g.isEpsNash_congr (fun t ht => g.trunc_of_lt _ ht) (hN n)) hlim' hFc hGc hL

/-- **Existence of limit points, for continuous costs.** Any sequence of
symmetric approximate Nash equilibria with `|P n| → ∞` and `ε n → 0` has a
subsequence whose policies converge at every date `t < T`; the limit,
truncated after `T`, is a mean field equilibrium. -/
theorem exists_isEquilibrium_of_isEpsNash_cont {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    ∃ (a : Policy X) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ t < g.T, ∀ x y, Tendsto (fun n => α (φ n) t x y) atTop (𝓝 (a t x y))) ∧
      g.IsEquilibrium a (g.flow a) := by
  set v : ℕ → Fin g.T → X → X → ℝ := fun n t => α n t
  have hK' : IsCompact (Set.univ.pi fun _ : Fin g.T => Set.univ.pi fun _ : X => g.distSet) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => g.isCompact_distSet
  obtain ⟨w, -, φ, hφ, hw⟩ := hK'.tendsto_subseq (x := v)
    (fun n => fun t _ => fun x _ => hα n t x)
  set a : Policy X := fun t x y => if h : t < g.T then w ⟨t, h⟩ x y else 0
  have hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α (φ n) t x y) atTop (𝓝 (a t x y)) := by
    intro t ht x y
    have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hw ⟨t, ht⟩) x) y
    simpa [a, ht, v] using this
  refine ⟨g.trunc a, φ, hφ, fun t ht x y => by rw [g.trunc_of_lt a ht]; exact hlim t ht x y, ?_⟩
  exact g.isEquilibrium_of_tendsto_cont (hP.comp hφ.tendsto_atTop) (fun n => hα _)
    (hε.comp hφ.tendsto_atTop) (fun n => hN _) hlim hFc hGc hL

end Game

end MFG

end Econ
