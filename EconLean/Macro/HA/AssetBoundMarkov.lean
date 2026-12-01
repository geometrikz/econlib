/-
# The endogenous asset bound with persistent (Markov) income

Schechtman–Escudero (1977); Aiyagari (1994), §II; Ljungqvist–Sargent chs. 17–18.
Bounded wealth with Markov income is known: Huggett (1993), Rabault (2002,
JEDC), Açıkgöz (2018), Ma–Stachurski–Toda (2020). What is new here is only the
proof device: minimizing `c - (R - 1) a`, which avoids comparing income states.

`Macro/HA/AssetBound` derives an upper bound `A` on assets for the income
fluctuation problem when income is **i.i.d.** Its first step compares
consumption across income states (`cons_le_of_le_policy`), which needs every
row of the transition matrix to be equal. This file removes that hypothesis:
the bound holds for any **finite Markov chain** of income, with the same
constants. The side condition `A ≥ ȳ / R` of `AssetBound` is dropped; it was
redundant there too (`hEC` forces `C* ≥ ȳ`, so `A ≥ C*/(R - 1) > ȳ / R`), so
this is a cleaner statement, not a stronger one.

**Setting.** As in `AssetBound`: cash on hand `h(a, z) = R a + y(z)` with
`R > 1` and `0 ≤ y(z) ≤ ȳ`; utility with the Inada-type condition and the
Euler gap conditions (`EulerGap` with income gap `0` for all `c > 0`, and with
gap `ȳ` for `c > C*`). The transition matrix `Q` is arbitrary.

**Results.**
* `policy_lt_self_markov`: for any `A > 0` with `C* ≤ (R - 1) A`, households
  with assets `a ≥ A` run them down, `g(a, z) < a`, in every income state.
* `policy_le_max_markov`, `policy_lt_kbar_markov`: `[0, A]` is absorbing, and
  the cap `k̄` is slack once `A < k̄`.
* `measure_gt_eq_zero_markov`: every stationary distribution puts no mass above
  `A`.
* `AiyagariEconomy.household_cap_slack_markov`: the Aiyagari household version.
* `persistentHousehold_assetBound`: an instance with persistent income
  (stay probability `9/10`), `u = √c`, `R = 11/10`, `β = 1/2`: with `A = 15 < 20`
  the cap is slack and stationary distributions live on `[0, 15]`.

**Proof idea (new).** Suppose some state with `a ≥ A` has `g ≥ a`. Among such
states (a compact set) pick `s₀` minimizing the **consumption net of the
annuity value of assets**, `c - (R - 1) a`; write `c₀` and `d₀` for its
consumption and this minimum. Then `d₀ ≤ ȳ`, since `c = R a + y - g ≤ (R - 1) a + ȳ`
when `g ≥ a`. Tomorrow, from `a₁ = g(s₀) ≥ a₀`, in any income state:
* if assets again do not fall, minimality gives
  `c' ≥ d₀ + (R - 1) a₁ ≥ d₀ + (R - 1) a₀ = c₀`;
* if assets fall, `c' > (R - 1) a₁ ≥ (R - 1) a₀ = c₀ - d₀`.

So `c' ≥ c₀ - ȳ` in every state. If `c₀ > C*`, this contradicts the Euler gap
with income gap `ȳ`. If `c₀ ≤ C* ≤ (R - 1) A ≤ (R - 1) a₀`, then `d₀ ≤ 0` and
`c' ≥ c₀` in every state, contradicting the Euler gap with gap `0` (`β R < 1`).
Only same-state monotonicity is used (for `policy_le_max_markov`), never a
comparison across income states. We are not aware of a reference for minimizing
`c - (R - 1) a` (rather than `c`) in this derivative-free form.

**Scope.** As in `AssetBound`: the borrowing limit is `0`; utility must be
finite at `0` with `u'(0+) = ∞` (`√c` qualifies; log and CRRA with `σ ≥ 1` do
not); `R > 1`; "slack" means the capped problem's policy never reaches the
cap, not that it equals the uncapped problem's policy. The Euler gap with
income gap `ȳ` is a condition on `u` alone, so persistence does not change `C*`
or `A`; tighter, persistence-dependent bounds are not studied (the example's
`A = 15` is not tight).
-/
module

public import EconLean.Macro.HA.AssetBound

@[expose] public section

namespace Econ

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace StochSavings

variable {Z : Type*} [Fintype Z] [TopologicalSpace Z] [DiscreteTopology Z] {M : StochSavings Z}
  {g : M.S × Z → M.S}

/-- **The endogenous asset bound with Markov income.** For any `A > 0` with
`C* ≤ (R - 1) A`, households with assets `a ≥ A` run them down, in every income
state, for an arbitrary income transition matrix. -/
theorem policy_lt_self_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A)
    (s : M.S × Z) (hs : A ≤ s.1) : (g s : ℝ) < s.1 := by
  by_contra hns
  rw [not_lt] at hns
  have : CompactSpace M.S := isCompact_iff_compactSpace.1 isCompact_Icc
  let N : Set (M.S × Z) := {t | A ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ g t}
  have hNc : IsClosed N :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp hgc))
  have hcc : Continuous (M.cons g) := M.continuous_h.sub (continuous_subtype_val.comp hgc)
  have hdc : Continuous fun t : M.S × Z => M.cons g t - (R - 1) * (t.1 : ℝ) :=
    hcc.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  obtain ⟨s₀, hs₀, hmin⟩ := hNc.isCompact.exists_isMinOn ⟨s, hs, hns⟩ hdc.continuousOn
  set c₀ := M.cons g s₀ with hc₀def
  set a₀ : ℝ := (s₀.1 : ℝ) with ha₀def
  set a₁ : ℝ := (g s₀ : ℝ) with ha₁def
  have hR1 : 0 ≤ R - 1 := by linarith
  have ha₀A : A ≤ a₀ := hs₀.1
  have ha₁ : a₀ ≤ a₁ := hs₀.2
  have hcons : ∀ t : M.S × Z, M.cons g t = R * (t.1 : ℝ) + inc t.2 - g t := fun t => by
    unfold cons; rw [hh]
  -- `d₀ ≤ ȳ`
  have hd₀ : c₀ - (R - 1) * a₀ ≤ ybar := by
    rw [hc₀def, hcons]; linarith [hincb s₀.2]
  -- tomorrow's consumption
  have hnext : ∀ z', c₀ ≤ M.cons g (g s₀, z') ∨
      c₀ - (c₀ - (R - 1) * a₀) < M.cons g (g s₀, z') := fun z' => by
    by_cases ht : ((g s₀ : M.S) : ℝ) ≤ g (g s₀, z')
    · left
      have hm := hmin (show (g s₀, z') ∈ N from ⟨hs₀.1.trans hs₀.2, ht⟩)
      have : (R - 1) * a₀ ≤ (R - 1) * a₁ := mul_le_mul_of_nonneg_left ha₁ hR1
      change c₀ - (R - 1) * a₀ ≤ M.cons g (g s₀, z') - (R - 1) * a₁ at hm
      linarith
    · right
      rw [not_le] at ht
      have : (R - 1) * a₀ ≤ (R - 1) * a₁ := mul_le_mul_of_nonneg_left ha₁ hR1
      rw [hcons]
      change c₀ - (c₀ - (R - 1) * a₀) < R * a₁ + inc z' - g (g s₀, z')
      nlinarith [hinc0 z']
  have hc₀pos : 0 < c₀ := cons_pos hg hI s₀ (by linarith)
  by_cases hbig : Cstar < c₀
  · -- Euler gap with income gap `ȳ`
    obtain ⟨d, hd0, hdε, hdR, hgap⟩ := hEC _ hbig a₁ (by linarith)
    have hp : ∀ z', c₀ - ybar ≤ M.cons g (g s₀, z') := fun z' => by
      have hyb : 0 ≤ ybar := (hinc0 s₀.2).trans (hincb s₀.2)
      rcases hnext z' with h | h <;> linarith
    have := euler_ineq hg hh (by linarith) s₀ hd0.le hdε hdR hp
    linarith
  · -- Euler gap with income gap `0`
    rw [not_lt] at hbig
    have hd₀0 : c₀ - (R - 1) * a₀ ≤ 0 := by
      have : (R - 1) * A ≤ (R - 1) * a₀ := mul_le_mul_of_nonneg_left ha₀A hR1
      linarith
    obtain ⟨d, hd0, hdε, hdR, hgap⟩ := hE0 _ hc₀pos a₁ (by linarith)
    rw [sub_zero] at hdR hgap
    have hp : ∀ z', c₀ ≤ M.cons g (g s₀, z') := fun z' => by
      rcases hnext z' with h | h <;> linarith
    have := euler_ineq hg hh (by linarith) s₀ hd0.le hdε hdR hp
    linarith

/-- **`[0, A]` is absorbing with Markov income**: `g(a, z) ≤ max(A, a)`. -/
theorem policy_le_max_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A) (s : M.S × Z) :
    (g s : ℝ) ≤ max A s.1 := by
  by_cases hs : A ≤ s.1
  · exact (policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s hs).le.trans
      (le_max_right _ _)
  · rw [not_le] at hs
    by_cases hAk : A ≤ M.kbar
    · let sA : M.S × Z := (⟨A, hA0.le, hAk⟩, s.2)
      have h1 := policy_mono hg (s₁ := s) (s₂ := sA) (fun _ => rfl)
        (by simp only [sA, hh]; nlinarith)
      have h2 := policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC sA le_rfl
      exact (h1.trans h2.le).trans (le_max_left _ _)
    · exact ((g s).2.2.trans (not_le.1 hAk).le).trans (le_max_left _ _)

/-- **The asset cap is slack with Markov income** once `A < k̄`. -/
theorem policy_lt_kbar_markov (hg : ∀ s, M.toStochDynProg.policy s = {g s})
    (hgc : Continuous g) {R ybar Cstar A : ℝ} {inc : Z → ℝ}
    (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A) (hAk : A < M.kbar)
    (s : M.S × Z) : (g s : ℝ) < M.kbar := by
  by_cases hs : A ≤ s.1
  · exact (policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s hs).trans_le
      s.1.2.2
  · have := policy_le_max_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s
    rw [max_eq_left (not_le.1 hs).le] at this
    linarith

/-- **Every stationary distribution lives on `[0, A]`** with Markov income. -/
theorem measure_gt_eq_zero_markov [MeasurableSpace Z] [BorelSpace Z]
    (hg : ∀ s, M.toStochDynProg.policy s = {g s}) (hgc : Continuous g)
    {R ybar Cstar A : ℝ} {inc : Z → ℝ} (hh : ∀ k z, M.h k z = R * k + inc z) (hR : 1 < R)
    (hinc0 : ∀ z, 0 ≤ inc z) (hincb : ∀ z, inc z ≤ ybar)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap M.u M.β R 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap M.u M.β R ybar c)
    (hA0 : 0 < A) (hAC : Cstar ≤ (R - 1) * A)
    (hgm : Measurable g) (μ : Measure (M.S × Z)) [IsProbabilityMeasure μ]
    (hμ : Kernel.Invariant (policyKernel M.Q g hgm) μ) : μ {s | A < (s.1 : ℝ)} = 0 :=
  measure_gt_eq_zero_of_bound hgc (policy_le_max_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC)
    (fun s hs => policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0 hAC s hs.le) hgm μ hμ

end StochSavings

/-! ### A household with persistent income -/

/-- **A household with persistent income**: as `StochSavings.riskyHousehold`
(`u = √c`, `R = 11/10`, `β = 1/2`, income `y ∈ {0, 1}`, cap `k̄ = 20`), but
income stays in its current state with probability `9/10`. -/
noncomputable def StochSavings.persistentHousehold : StochSavings (Fin 2) where
  u := Real.sqrt
  h := fun a z => 11 / 10 * a + ![0, 1] z
  Q := fun z z' => if z = z' then 9 / 10 else 1 / 10
  β := 1 / 2
  kbar := 20
  Q_nonneg := fun _ _ => by split_ifs <;> norm_num
  Q_sum := fun z => by fin_cases z <;> norm_num [Fin.sum_univ_two]
  β_pos := by norm_num
  β_lt_one := by norm_num
  kbar_pos := by norm_num
  u_continuous := Real.continuous_sqrt
  u_mono := fun _ _ _ _ h => Real.sqrt_le_sqrt h
  u_strictConcave := Real.strictConcaveOn_sqrt
  h_continuous := fun _ => (continuous_const.mul continuous_id).add continuous_const
  h_nonneg := fun z k hk => by fin_cases z <;> simp <;> positivity
  h_concave := fun z => ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination (![(0 : ℝ), 1] z) * hab)⟩

/-- Income in `persistentHousehold` is not i.i.d.: the rows of `Q` differ. -/
theorem StochSavings.persistentHousehold_not_iid :
    StochSavings.persistentHousehold.Q 0 0 ≠ StochSavings.persistentHousehold.Q 1 0 := by
  norm_num [StochSavings.persistentHousehold]

/-- **The asset cap is slack with persistent income**: with `A = 15 < k̄ = 20`,
households with assets `a ≥ 15` run them down in both income states, saving is
strictly below the cap, a stationary wealth distribution exists, and every
stationary wealth distribution lives on `[0, 15]`. -/
theorem StochSavings.persistentHousehold_assetBound :
    ∃ g : StochSavings.persistentHousehold.S × Fin 2 → StochSavings.persistentHousehold.S,
      Continuous g ∧ (∀ s, StochSavings.persistentHousehold.toStochDynProg.policy s = {g s}) ∧
      (∀ s, (15 : ℝ) ≤ s.1 → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < 20) ∧
      ∃ (hg : Measurable g) (μ : Measure (StochSavings.persistentHousehold.S × Fin 2)),
        IsProbabilityMeasure μ ∧
          Kernel.Invariant (policyKernel StochSavings.persistentHousehold.Q g hg) μ ∧
        ∀ ν : Measure (StochSavings.persistentHousehold.S × Fin 2), IsProbabilityMeasure ν →
          Kernel.Invariant (policyKernel StochSavings.persistentHousehold.Q g hg) ν →
            ν {s | (15 : ℝ) < s.1} = 0 := by
  set M := StochSavings.persistentHousehold
  obtain ⟨g, hgc, hg, hgm, μ, hμp, hμ⟩ := M.exists_stationary
  have hh : ∀ k z, M.h k z = 11 / 10 * k + ![(0 : ℝ), 1] z := fun _ _ => rfl
  have hinc0 : ∀ z, (0 : ℝ) ≤ ![(0 : ℝ), 1] z := fun z => by fin_cases z <;> norm_num
  have hincb : ∀ z, ![(0 : ℝ), 1] z ≤ 1 := fun z => by fin_cases z <;> norm_num
  have hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < M.u d - M.u 0 := sqrt_inada
  have hu : M.u = Real.sqrt := rfl
  have hβ : M.β = 1 / 2 := rfl
  have hE0 : ∀ c, 0 < c → EulerGap M.u M.β (11 / 10) 0 c := fun c hc => by
    rw [hu, hβ]; exact sqrt_eulerGap (by norm_num) (by norm_num) (by norm_num) le_rfl (by nlinarith)
  have hEC : ∀ c, (3 / 2 : ℝ) < c → EulerGap M.u M.β (11 / 10) 1 c := fun c hc => by
    rw [hu, hβ]; exact sqrt_eulerGap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by nlinarith)
  have hR : (1 : ℝ) < 11 / 10 := by norm_num
  have hA0 : (0 : ℝ) < 15 := by norm_num
  have hAC : (3 / 2 : ℝ) ≤ (11 / 10 - 1) * 15 := by norm_num
  refine ⟨g, hgc, hg, fun s hs => StochSavings.policy_lt_self_markov hg hgc hh hR hinc0 hincb hI
    hE0 hEC hA0 hAC s hs, fun s => StochSavings.policy_lt_kbar_markov hg hgc hh hR hinc0 hincb
    hI hE0 hEC hA0 hAC (by show (15 : ℝ) < 20; norm_num) s, hgm, μ, hμp, hμ,
    fun ν _ hν => StochSavings.measure_gt_eq_zero_markov hg hgc hh hR hinc0 hincb hI hE0 hEC hA0
      hAC hgm ν hν⟩

/-! ### The Aiyagari household with Markov income -/

namespace AiyagariEconomy

variable {Z : Type*} [Fintype Z] [TopologicalSpace Z] [DiscreteTopology Z] (E : AiyagariEconomy Z)

/-- **The asset cap is slack for the Aiyagari household with Markov income**
at any `r > 0` with the Euler gap conditions: with `ȳ = w(r) ē`, any `A > 0`
with `C* ≤ r A` and `A < k̄` works, for an arbitrary efficiency-unit chain. -/
theorem household_cap_slack_markov (r : Icc E.rlo E.rhi) (hr : 0 < (r : ℝ)) {emax Cstar A : ℝ}
    (he : ∀ z, E.e z ≤ emax)
    (hI : ∀ K ε : ℝ, 0 < ε → ∃ d, 0 < d ∧ d ≤ ε ∧ K * d < E.u d - E.u 0)
    (hE0 : ∀ c, 0 < c → EulerGap E.u E.β (1 + r) 0 c)
    (hEC : ∀ c, Cstar < c → EulerGap E.u E.β (1 + r) (E.firm.wage r * emax) c)
    (hA0 : 0 < A) (hAC : Cstar ≤ r * A)
    (hAk : A < E.kbar) {g : E.household.S × Z → E.household.S}
    (hg : ∀ s, (E.household.slice r).toStochDynProg.policy s = {g s}) (hgc : Continuous g) :
    (∀ s, A ≤ (s.1 : ℝ) → (g s : ℝ) < s.1) ∧ (∀ s, (g s : ℝ) < E.kbar) ∧
      ∀ [MeasurableSpace Z] [BorelSpace Z] (hgm : Measurable g) (μ : Measure (E.household.S × Z))
        [IsProbabilityMeasure μ], Kernel.Invariant (policyKernel E.Q g hgm) μ →
        μ {s | A < (s.1 : ℝ)} = 0 := by
  set M := E.household.slice r
  have hw := (E.firm.wage_pos E.mem_Ioi (r := r)).le
  have hh : ∀ k z, M.h k z = (1 + r) * k + E.firm.wage r * E.e z := fun _ _ => rfl
  have hinc0 : ∀ z, 0 ≤ E.firm.wage r * E.e z := fun z => mul_nonneg hw (E.e_nonneg z)
  have hincb : ∀ z, E.firm.wage r * E.e z ≤ E.firm.wage r * emax := fun z =>
    mul_le_mul_of_nonneg_left (he z) hw
  have hR : (1 : ℝ) < 1 + r := by linarith
  have hAC' : Cstar ≤ (1 + r - 1) * A := by rw [add_sub_cancel_left]; exact hAC
  refine ⟨fun s hs => StochSavings.policy_lt_self_markov hg hgc hh hR hinc0 hincb hI hE0 hEC
    hA0 hAC' s hs, fun s => StochSavings.policy_lt_kbar_markov hg hgc hh hR hinc0 hincb hI
    hE0 hEC hA0 hAC' hAk s, fun hgm μ _ hμ => ?_⟩
  exact StochSavings.measure_gt_eq_zero_markov (M := M) hg hgc hh hR hinc0 hincb hI hE0 hEC hA0
    hAC' hgm μ hμ

end AiyagariEconomy

end Econ
