/-
# Limits of N-player equilibria are mean field equilibria

The converse of `Macro/MFG/NPlayer` (`isEpsNash_of_isEquilibrium`): every
limit point of symmetric approximate Nash equilibria of large finite games is
a mean field equilibrium (cf. Lacker 2016, "A general characterization of the
mean field limit for stochastic differential games", PTRF, for open-loop
equilibria; Fischer 2017, AAP; Carmona–Delarue 2018, vol. II ch. 6). The
finite-state discrete-time model follows Gomes–Mohr–Souza (2010); the forward
direction for such games is in Doncel–Gast–Gaujal (2019).

**Results.**
* `cost_le_of_isEpsNash` (finite `N`): if every player using `α` is an
  `ε`-Nash equilibrium of the `N`-player game (`N ≥ 2`) and `F`, `G` are
  `K`-Lipschitz on distributions, then `α` is an approximate mean field
  equilibrium: against the flow `m = flow α` it is optimal up to
  `ε + 2 (T + 1) K / √(N - 1)`.
* `isEquilibrium_of_tendsto` (the limit theorem): given player sets `P n`
  with `|P n| → ∞`, symmetric profiles `α n` that are `ε n`-Nash with
  `ε n → 0`, and `α n t → a t` pointwise at dates `t < T`, and with each
  control cost `L t x` continuous on distributions, `trunc a` (`a` at dates
  `t < T`, staying put afterwards) with its flow is a mean field equilibrium.
  `isEquilibrium_of_tendsto_all`: if `α n → a` at every date, `(a, flow a)`
  itself is one. `flow_congr`, `cost_congr`: dates `t ≥ T` affect no cost.
* `tendsto_flow`, `admissible_of_tendsto`: population flows depend
  continuously on the policy, and limits of admissible policies are
  admissible.
* `isEquilibrium_of_tendsto_of_admissible`: if the limit `a` is admissible,
  `(a, flow a)` itself is a mean field equilibrium.
* `exists_isEquilibrium_of_isEpsNash`: since policies at dates `t < T` live
  in a compact set, any such sequence of approximate equilibria has a
  convergent subsequence, so a mean field equilibrium exists whose restriction
  to dates `t < T` is a limit point of the `α n` (the policy after `T` is
  irrelevant to costs).

**Scope.** Symmetric profiles only (all players use the same policy), with
independent transitions, as in `Macro/MFG/NPlayer`; deviations are to Markov
policies of the deviator's own state (a weaker premise, so a stronger
converse). Asymmetric open-loop equilibria can have randomized (weak) mean
field limits (Lacker 2016); limits of closed-loop equilibria need extra
conditions and can fail to be mean field equilibria (Lacker 2020, AAP;
Doncel–Gast–Gaujal 2016 give a counterexample). Neither is formalized. `F`,
`G` are assumed Lipschitz (Euclidean norm) on distributions here; the
version under mere continuity is in `Macro/MFG/NPlayerLimitCont`. Lower
semicontinuous `L` is not formalized.
-/
module

public import EconLean.Macro.MFG.NPlayerCont

@[expose] public section

universe u

namespace Econ

namespace MFG

open Finset Filter Topology

namespace Game

variable {X : Type*} [Fintype X] [DecidableEq X] (g : Game X)

/-- **Finite-`N` converse.** If the profile in which every player uses the admissible `α` is an
`ε`-Nash equilibrium of the `N`-player game (`N ≥ 2`) with `K`-Lipschitz
congestion and terminal costs, then `α` is optimal against its own flow up to
`ε + 2 (T + 1) K / √(N - 1)`. -/
theorem cost_le_of_isEpsNash {P : Type*} [Fintype P] [DecidableEq P] (hP : 1 < Fintype.card P)
    {α : Policy X} (hα : α.Admissible) {ε : ℝ} (hN : g.IsEpsNash (fun _ : P => α) ε)
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    {β : Policy X} (hβ : β.Admissible) :
    g.cost α (g.flow α) ≤
      g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card P - 1))) := by
  have hne : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := hne
  have hn : 0 < Fintype.card {j // j ≠ i} := by
    have h1 := card_others i
    have : (0 : ℝ) < Fintype.card {j // j ≠ i} := by
      rw [h1]; have : (1 : ℝ) < Fintype.card P := by exact_mod_cast hP
      linarith
    exact_mod_cast this
  set δ := K / Real.sqrt (Fintype.card P - 1)
  have hδ : δ = K / Real.sqrt (Fintype.card {j // j ≠ i}) := by rw [card_others]
  set Fb : ℕ → X → ℝ := fun t x => iidMean (g.flow α t) fun z : {j // j ≠ i} → X =>
    g.F t (emp z) x
  set Gb : X → ℝ := fun x => iidMean (g.flow α g.T) fun z : {j // j ≠ i} → X => g.G (emp z) x
  have hmd : ∀ t, IsDist (g.flow α t) := g.flow_isDist hα
  have hFb : ∀ t < g.T, ∀ x, |Fb t x - g.F t (g.flow α t) x| ≤ δ := fun t ht x => by
    rw [hδ]
    exact abs_iidMean_sub_le (hmd t) hn hK x fun μ hμ => hFL t ht μ _ hμ (hmd t) x
  have hGb : ∀ x, |Gb x - g.G (g.flow α g.T) x| ≤ δ := fun x => by
    rw [hδ]
    exact abs_iidMean_sub_le (hmd g.T) hn hK x fun μ hμ => hGL μ _ hμ (hmd g.T) x
  have e1 : g.costN (fun _ : P => α) i = g.costAgainst α Fb Gb :=
    g.costN_eq_costAgainst hα (fun _ _ => rfl)
  have e2 : g.costN (Function.update (fun _ : P => α) i β) i = g.costAgainst β Fb Gb := by
    rw [g.costN_eq_costAgainst hα (fun j hj => Function.update_of_ne hj _ _),
      Function.update_self]
  have hnash := hN i β hβ
  rw [e1, e2] at hnash
  rw [g.cost_eq_costAgainst, g.cost_eq_costAgainst]
  have d1 := g.abs_costAgainst_sub_le hα hFb hGb
  have d2 := g.abs_costAgainst_sub_le hβ hFb hGb
  rw [abs_le] at d1 d2
  linarith [d1.1, d2.2]

omit [DecidableEq X] in
/-- Limits of admissible policies are admissible. -/
theorem admissible_of_tendsto {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {a : Policy X}
    (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y))) : a.Admissible :=
  fun t x => ⟨fun y => ge_of_tendsto' (hlim t x y) fun n => (hα n t x).1 y,
    tendsto_nhds_unique (tendsto_finsetSum _ fun y _ => hlim t x y)
      (by simp_rw [(hα _ t x).2]; exact tendsto_const_nhds)⟩

omit [DecidableEq X] in
/-- Population flows depend continuously on the policy. -/
theorem tendsto_flow {α : ℕ → Policy X} {a : Policy X}
    (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y))) :
    ∀ t x, Tendsto (fun n => g.flow (α n) t x) atTop (𝓝 (g.flow a t x))
  | 0, _ => tendsto_const_nhds
  | t + 1, x => tendsto_finsetSum _ fun y _ => (tendsto_flow hlim t y).mul (hlim t y x)

omit [DecidableEq X] in
/-- Lipschitz costs are continuous along converging flows. -/
theorem tendsto_of_lipschitz {H : (X → ℝ) → X → ℝ} {K : ℝ}
    (hL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |H μ x - H ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    {μ : ℕ → X → ℝ} {ν : X → ℝ} (hμ : ∀ n, IsDist (μ n)) (hν : IsDist ν)
    (hlim : ∀ y, Tendsto (fun n => μ n y) atTop (𝓝 (ν y))) (x : X) :
    Tendsto (fun n => H (μ n) x) atTop (𝓝 (H ν x)) := by
  have h0 : Tendsto (fun n => K * Real.sqrt (∑ y, (μ n y - ν y) ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun n => K * Real.sqrt (∑ y, (μ n y - ν y) ^ 2)) atTop
        (𝓝 (K * Real.sqrt (∑ y, (ν y - ν y) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp
        (tendsto_finsetSum _ fun y _ => ((hlim y).sub tendsto_const_nhds).pow 2) |>.const_mul K
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hL _ _ (hμ n) hν x) h0

omit [DecidableEq X] in
/-- Costs against given environments are continuous in the policy and the
environment, provided each control cost `L t x` is continuous on
distributions. -/
theorem tendsto_costAgainst {β : ℕ → Policy X} {b : Policy X} (hβ : ∀ n, (β n).Admissible)
    (hlim : ∀ t x y, Tendsto (fun n => β n t x y) atTop (𝓝 (b t x y)))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p})
    {Fe : ℕ → ℕ → X → ℝ} {Fl : ℕ → X → ℝ} {Ge : ℕ → X → ℝ} {Gl : X → ℝ}
    (hF : ∀ t < g.T, ∀ x, Tendsto (fun n => Fe n t x) atTop (𝓝 (Fl t x)))
    (hG : ∀ x, Tendsto (fun n => Ge n x) atTop (𝓝 (Gl x))) :
    Tendsto (fun n => g.costAgainst (β n) (Fe n) (Ge n)) atTop
      (𝓝 (g.costAgainst b Fl Gl)) := by
  have hb := admissible_of_tendsto hβ hlim
  unfold costAgainst
  refine Tendsto.add (tendsto_finsetSum _ fun t ht => tendsto_finsetSum _ fun x _ => ?_)
    (tendsto_finsetSum _ fun x _ => (g.tendsto_flow hlim _ x).mul (hG x))
  have ht' := mem_range.1 ht
  refine (g.tendsto_flow hlim t x).mul (Tendsto.add ?_ (hF t ht' x))
  have hrow : Tendsto (fun n => β n t x) atTop (𝓝[{p | IsDist p}] (b t x)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun y => hlim t x y,
      Eventually.of_forall fun n => hβ n t x⟩
  exact ((hL t ht' x) (b t x) (hb t x)).tendsto.comp hrow

/-- Truncation of a policy after the horizon: keep `a` at dates `t < T` and
stay put afterwards (the policy after `T` affects no cost). -/
def trunc (a : Policy X) : Policy X := fun t x y =>
  if t < g.T then a t x y else if x = y then 1 else 0

theorem trunc_of_lt (a : Policy X) {t : ℕ} (ht : t < g.T) : g.trunc a t = a t := by
  funext x y; simp [trunc, ht]

theorem trunc_admissible {a : Policy X} (ha : ∀ t < g.T, ∀ x, IsDist (a t x)) :
    (g.trunc a).Admissible := fun t x => by
  by_cases ht : t < g.T
  · rw [g.trunc_of_lt a ht]; exact ha t ht x
  · have e : g.trunc a t x = fun y => if x = y then 1 else 0 := by
      funext y; simp [trunc, ht]
    rw [e]
    exact ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩

omit [DecidableEq X] in
/-- The flow up to `T` only depends on the policy at dates `t < T`. -/
theorem flow_congr {β β' : Policy X} (h : ∀ t < g.T, β t = β' t) :
    ∀ t ≤ g.T, g.flow β t = g.flow β' t
  | 0, _ => rfl
  | t + 1, ht => by
    funext x'
    show ∑ x, g.flow β t x * β t x x' = ∑ x, g.flow β' t x * β' t x x'
    rw [flow_congr h t (by omega), h t (by omega)]

omit [DecidableEq X] in
theorem cost_congr {β β' : Policy X} (h : ∀ t < g.T, β t = β' t) (m : ℕ → X → ℝ) :
    g.cost β m = g.cost β' m := by
  unfold cost controlCost
  rw [g.envCost_congr (g.flow_congr h)]
  congr 1
  exact sum_congr rfl fun t ht => by
    rw [g.flow_congr h t (mem_range.1 ht).le, h t (mem_range.1 ht)]

omit [DecidableEq X] in
theorem cost_congr_env (β : Policy X) {m m' : ℕ → X → ℝ} (h : ∀ t ≤ g.T, m t = m' t) :
    g.cost β m = g.cost β m' := by
  unfold cost envCost
  rw [h g.T le_rfl]
  congr 2
  exact sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht).le]

/-- Core of the limit theorem, for policies converging at **all** dates. -/
theorem isEquilibrium_of_tendsto_all {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) := by
  have ha := admissible_of_tendsto hα hlim
  refine ⟨ha, fun _ _ => rfl, fun β hβ => ?_⟩
  have hfl := g.tendsto_flow hlim
  have hmd : ∀ n t, IsDist (g.flow (α n) t) := fun n => g.flow_isDist (hα n)
  have hF : ∀ t < g.T, ∀ x, Tendsto (fun n => g.F t (g.flow (α n) t) x) atTop
      (𝓝 (g.F t (g.flow a t) x)) := fun t ht x =>
    tendsto_of_lipschitz (hFL t ht) (fun n => hmd n t) (g.flow_isDist ha t) (hfl t) x
  have hG : ∀ x, Tendsto (fun n => g.G (g.flow (α n) g.T) x) atTop
      (𝓝 (g.G (g.flow a g.T) x)) := fun x =>
    tendsto_of_lipschitz hGL (fun n => hmd n g.T) (g.flow_isDist ha g.T) (hfl g.T) x
  -- the left side: cost of `α n` against its own flow
  have hl : Tendsto (fun n => g.cost (α n) (g.flow (α n))) atTop (𝓝 (g.cost a (g.flow a))) := by
    simp_rw [g.cost_eq_costAgainst]
    exact g.tendsto_costAgainst hα hlim hL hF hG
  -- the right side: deviation cost plus vanishing error
  have hr0 : Tendsto (fun n => g.cost β (g.flow (α n))) atTop (𝓝 (g.cost β (g.flow a))) := by
    simp_rw [g.cost_eq_costAgainst]
    exact g.tendsto_costAgainst (fun _ => hβ) (fun _ _ _ => tendsto_const_nhds) hL hF hG
  have hcard : Tendsto (fun n => ((Fintype.card (P n) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hP
  have he : Tendsto (fun n => 2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card (P n) - 1))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt ((Fintype.card (P n) : ℝ) - 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) hcard |>.congr
        fun n => by ring)
    have h2 := Tendsto.div_atTop (tendsto_const_nhds (x := K)) h1
    simpa using (h2.const_mul ((g.T : ℝ) + 1)).const_mul 2
  have hr : Tendsto (fun n => g.cost β (g.flow (α n)) + ε n +
      2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card (P n) - 1)))) atTop
      (𝓝 (g.cost β (g.flow a))) := by
    simpa using (hr0.add hε).add he
  have hev : ∀ᶠ n in atTop, 1 < Fintype.card (P n) := hP.eventually_gt_atTop 1
  exact le_of_tendsto_of_tendsto hl hr (hev.mono fun n hn =>
    g.cost_le_of_isEpsNash hn (hα n) (hN n) hK hFL hGL hβ)

/-- **Limits of `N`-player equilibria are mean field equilibria.** Let `P n`
be finite player sets with `|P n| → ∞`, and let the profile in which every
player uses the admissible policy `α n` be an `ε n`-Nash equilibrium of the `N`-player game
with `ε n → 0`. Suppose `α n t → a t` pointwise at every date `t < T` (later
dates affect no cost), `F` and `G` are `K`-Lipschitz on distributions, and each
control cost `L t x` is continuous on distributions. Then `a` (truncated after
`T`) together with its flow is a mean field equilibrium. -/
theorem isEquilibrium_of_tendsto {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium (g.trunc a) (g.flow (g.trunc a)) := by
  -- truncated sequence: same costs, converges at every date
  set α' : ℕ → Policy X := fun n => g.trunc (α n)
  have hagree : ∀ n, ∀ t < g.T, α' n t = α n t := fun n t ht => g.trunc_of_lt _ ht
  have hα' : ∀ n, (α' n).Admissible := fun n => g.trunc_admissible fun t _ x => hα n t x
  have hlim' : ∀ t x y, Tendsto (fun n => α' n t x y) atTop (𝓝 (g.trunc a t x y)) := by
    intro t x y
    by_cases ht : t < g.T
    · simp only [α', trunc, ht, ite_true]; exact hlim t ht x y
    · simp only [α', trunc, ht, ite_false]; exact tendsto_const_nhds
  have hN' : ∀ n, g.IsEpsNash (fun _ : P n => α' n) (ε n) := by
    intro n i β hβ
    have hc : ∀ (pol pol' : P n → Policy X), (∀ k, ∀ t < g.T, pol k t = pol' k t) →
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
    have h1 := hN n i β hβ
    rw [hc (fun _ => α' n) (fun _ => α n) (fun _ t ht => hagree n t ht),
      hc (Function.update (fun _ => α' n) i β) (Function.update (fun _ => α n) i β)
        (fun k t ht => by
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, hagree n t ht])]
    exact h1
  exact g.isEquilibrium_of_tendsto_all hP hα' hε hN' hlim' hK hFL hGL hL

/-- If the limit policy is admissible (at every date), it is itself a mean
field equilibrium together with its flow. -/
theorem isEquilibrium_of_tendsto_of_admissible {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (ha : a.Admissible)
    (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) := by
  have h := g.isEquilibrium_of_tendsto hP hα hε hN hlim hK hFL hGL hL
  have hag : ∀ t < g.T, g.trunc a t = a t := fun t ht => g.trunc_of_lt a ht
  have hfl := g.flow_congr hag
  refine ⟨ha, fun _ _ => rfl, fun β hβ => ?_⟩
  have := h.optimal β hβ
  rw [g.cost_congr hag, g.cost_congr_env _ hfl, g.cost_congr_env β hfl] at this
  exact this

/-- **Existence of limit points.** Any sequence of symmetric approximate Nash
equilibria of games with more and more players and vanishing `ε n` has a
subsequence whose policies converge at every date `t < T`; the (truncated)
limit is a mean field equilibrium. -/
theorem exists_isEquilibrium_of_isEpsNash {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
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
  exact g.isEquilibrium_of_tendsto (hP.comp hφ.tendsto_atTop) (fun n => hα _)
    (hε.comp hφ.tendsto_atTop) (fun n => hN _) hlim hK hFL hGL hL

end Game

end MFG

end Econ
