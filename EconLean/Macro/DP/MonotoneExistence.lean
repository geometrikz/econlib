/-
# Existence of the stationary distribution for monotone Markov processes

Hopenhayn–Prescott (1992, Theorem 2); Bhattacharya–Lee (1988);
Stokey–Lucas–Prescott ch. 12.4; Kamihigashi–Stachurski (2014).

`MonotoneConvergence` proves that, under monotonicity and a uniform splitting
condition, the distribution of the state converges at a geometric rate in the
upper-set distance **to an invariant distribution assumed to exist**. This file
removes that assumption on the real line: the invariant distribution is
constructed as the limit of the iterates, using completeness of the space of
distributions in the upper-set (Kolmogorov) distance. This argument is due to
Dubins–Freedman (1966) and Bhattacharya–Lee (1988); Hopenhayn–Prescott's own
existence proof is order-theoretic, and Stokey–Lucas–Prescott (Thm 12.12) use
Feller continuity.

**Results.**
* `monotone_contraction` (any preordered space): under splitting, the
  distributions after `n` steps from **any two** initial distributions are
  within `(1 - δ)^⌊n/N⌋` on every measurable upper set.
* `abs_real_upperSet_le` (real line): a bound on `|μ(Ioi b) - ν(Ioi b)|` for
  all `b` gives the same bound on every upper set (on `ℝ` the upper sets are
  `∅`, `ℝ`, `Ioi a`, `Ici a`).
* `exists_invariant_of_monotone_mixing`: a monotone Markov kernel on `ℝ` with
  the splitting condition has an invariant distribution (convergence to it
  and its uniqueness are `hopenhayn_prescott`).
* `hopenhayn_prescott`: the main theorem on `ℝ`: there is a **unique**
  invariant distribution, and from every initial distribution the distribution
  after `n` periods is within `(1 - δ)^⌊n/N⌋` of it on every measurable upper
  set.
* `binaryShock`: a non-vacuous example. Next period's state is half of
  today's (clamped to `[0, 1]`) plus an independent fair coin worth `1/2`;
  the theorem applies with `N = 1`, `c = 1/2`, `δ = 1/2`. (Its invariant
  law is the uniform distribution on `[0, 1]`, which is not formalized here;
  from a point mass the iterates are discrete, so total-variation convergence
  fails while upper-set convergence holds.)

**Proof of existence.** Let `μₙ = μκⁿ` and `Fₙ(x) = μₙ(Iic x)`. By
`monotone_contraction` applied to `μ` and `μκᵏ`, `sup_x |Fₙ - Fₙ₊ₖ| ≤ (1 - δ)^⌊n/N⌋`,
so the CDFs are uniformly Cauchy and converge uniformly to some `F`. A
uniform limit of CDFs is monotone, right-continuous, and has limits `0` and
`1` at `∓∞`, so it is the CDF of a probability measure `π`
(`StieltjesFunction.measure`). Then `μₙ → π` in the upper-set distance; since
a monotone kernel is non-expansive in that distance, `μₙ₊₁ = κ μₙ → κ π`, so
`κ π = π`.

**Scope.** The state space is `ℝ`. Hopenhayn–Prescott work on a compact box
in `ℝⁿ` with a mixing condition between the extreme points and conclude weak
convergence; for a kernel on `[a, b]` (or one that first clamps the state into
`[a, b]`),
monotonicity makes their condition equivalent to uniform splitting (this
equivalence is not formalized here), so in one dimension the theorem here is the
Bhattacharya–Lee splitting theorem, with a stronger (uniform CDF, geometric)
conclusion. The splitting condition is uniform in the initial state: it fails for
models that drift without bound, such as a Gaussian AR(1), and holds typically
for transitions clamped to a compact interval (bounded range is not necessary:
`½δ₀ + ½N(x, 1)` splits). Product state spaces
`ℝ × Z` with `Z` a finite linear order and the componentwise order (the
Aiyagari–Huggett case `(a, z)`) are covered in `MonotoneExistenceProd`.
-/
module

public import EconLean.Macro.DP.MonotoneConvergence
public import Mathlib.Probability.CDF

@[expose] public section

namespace Econ

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

section General

variable {X : Type*} [MeasurableSpace X] [Preorder X]

omit [Preorder X] in
theorem iterComp_add (κ : Kernel X X) (μ : Measure X) (k : ℕ) :
    ∀ n, iterComp κ μ (k + n) = iterComp κ (iterComp κ μ k) n
  | 0 => rfl
  | n + 1 => by
    show κ ∘ₘ iterComp κ μ (k + n) = κ ∘ₘ iterComp κ (iterComp κ μ k) n
    rw [iterComp_add κ μ k n]

omit [Preorder X] in
theorem iterComp_of_invariant {κ : Kernel X X} {π : Measure X} (hπ : Kernel.Invariant κ π) :
    ∀ n, iterComp κ π n = π
  | 0 => rfl
  | n + 1 => by
    show κ ∘ₘ iterComp κ π n = π
    rw [iterComp_of_invariant hπ n]
    exact hπ

/-- Under splitting for `K` itself, after `b` steps the distributions from two
initial distributions are within `(1 - δ)^b` on every measurable upper set. -/
theorem upperDist_iterComp_le₂ {K : Kernel X X} [IsMarkovKernel K]
    (hK : IsMonotoneKernel K) {c : X} {δ : ℝ} (hδ1 : δ ≤ 1) (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ (K x).real (Iic c)) (hup : ∀ x, δ ≤ (K x).real (Ici c))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ b : ℕ, ∀ U, IsUpperSet U → MeasurableSet U →
      |(iterComp K μ b).real U - (iterComp K ν b).real U| ≤ (1 - δ) ^ b
  | 0 => fun U _ _ => by
    rw [pow_zero]
    show |μ.real U - ν.real U| ≤ 1
    have h1 : μ.real U ≤ 1 := measureReal_le_one
    have h2 : ν.real U ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.real U := measureReal_nonneg
    have h4 : 0 ≤ ν.real U := measureReal_nonneg
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  | b + 1 => fun U hU hUm => by
    have := isProbabilityMeasure_iterComp K μ b
    have := isProbabilityMeasure_iterComp K ν b
    have h := upperDist_comp_le_of_splitting hK hδ1 hIic hlow hup
      (upperDist_iterComp_le₂ hK hδ1 hIic hlow hup μ ν b) hU hUm
    rw [← pow_succ'] at h
    exact h

/-- **Monotone mixing is a contraction**: if `κ` is a monotone Markov kernel
with the splitting condition at `c` after `N` steps, then from any two initial
distributions the distributions after `n` periods are within
`(1 - δ)^⌊n/N⌋` on every measurable upper set. -/
theorem monotone_contraction {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) {U : Set X}
    (hU : IsUpperSet U) (hUm : MeasurableSet U) :
    |(iterComp κ μ n).real U - (iterComp κ ν n).real U| ≤ (1 - δ) ^ (n / N) := by
  have := isMarkovKernel_pow κ N
  have := isProbabilityMeasure_iterComp κ μ (n % N)
  have := isProbabilityMeasure_iterComp κ ν (n % N)
  rw [← Nat.mod_add_div n N, iterComp_pow, iterComp_pow, Nat.mod_add_div n N]
  exact upperDist_iterComp_le₂ (hmono.pow N) hδ1 hIic hlow hup _ _ _ U hU hUm

end General

/-! ### Upper sets of the real line -/

/-- On `ℝ`, a nonempty upper set other than `ℝ` lies between `Ioi a` and
`Ici a` for `a` its infimum. -/
theorem upperSet_Ioi_sInf_subset_subset_Ici {U : Set ℝ} (hU : IsUpperSet U) (hne : U.Nonempty)
    (huniv : U ≠ univ) : Ioi (sInf U) ⊆ U ∧ U ⊆ Ici (sInf U) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U := by
    by_contra h
    push Not at h
    exact huniv (eq_univ_of_forall h)
  have hbdd : BddBelow U := ⟨x, fun y hy => by
    by_contra hlt
    exact hx (hU (le_of_lt (lt_of_not_ge hlt)) hy)⟩
  refine ⟨fun z hz => ?_, fun y hy => csInf_le hbdd hy⟩
  obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt hne hz
  exact hU hyz.le hy

theorem abs_real_Ici_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε) (a : ℝ) :
    |μ.real (Ici a) - ν.real (Ici a)| ≤ ε := by
  set s : ℕ → Set ℝ := fun k => Ioi (a - 1 / (k + 1))
  have hanti : Antitone s := fun i j hij => Ioi_subset_Ioi (by
    have : (1 : ℝ) / (j + 1) ≤ 1 / (i + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    linarith)
  have hinter : ⋂ k, s k = Ici a := by
    ext y
    simp only [mem_iInter, mem_Ioi, mem_Ici, s]
    constructor
    · intro hy
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := hy k
      linarith
    · intro hy k
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      linarith
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Tendsto (fun k => ρ.real (s k)) atTop (𝓝 (ρ.real (Ici a))) := fun ρ _ => by
    have := tendsto_measure_iInter_atTop (μ := ρ) (fun k => measurableSet_Ioi.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ρ _⟩
    rw [hinter] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp this
  exact le_of_tendsto' (((hlim μ).sub (hlim ν)).abs) fun k => h _

/-- **Upper-set distance on `ℝ`**: a bound on `|μ(Ioi b) - ν(Ioi b)|` for all
`b` bounds `|μ(U) - ν(U)|` on every upper set `U`. -/
theorem abs_real_upperSet_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε) {U : Set ℝ}
    (hU : IsUpperSet U) : |μ.real U - ν.real U| ≤ ε := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simpa using hε
  by_cases huniv : U = univ
  · subst huniv
    simpa using hε
  obtain ⟨h1, h2⟩ := upperSet_Ioi_sInf_subset_subset_Ici hU hne huniv
  by_cases ha : sInf U ∈ U
  · have : U = Ici (sInf U) := subset_antisymm h2 fun y hy => by
      rcases (mem_Ici.1 hy).eq_or_lt with e | lt
      · exact e ▸ ha
      · exact h1 lt
    rw [this]
    exact abs_real_Ici_le h _
  · have : U = Ioi (sInf U) := subset_antisymm (fun y hy => lt_of_le_of_ne (h2 hy)
      fun e => ha (e ▸ hy)) h1
    rw [this]
    exact h _

theorem real_Iic_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iic x) = 1 - μ.real (Ioi x) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]

/-- Agreement on all `Ioi b` determines a probability measure on `ℝ`. -/
theorem eq_of_real_Ioi {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ b, μ.real (Ioi b) = ν.real (Ioi b)) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun a => ?_
  have e : μ.real (Iic a) = ν.real (Iic a) := by rw [real_Iic_eq, real_Iic_eq, h]
  rw [measureReal_def, measureReal_def] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-! ### Existence on the real line -/

section Real

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

/-- **Existence of the invariant distribution** under monotone mixing on `ℝ`
(Bhattacharya–Lee 1988; cf. Hopenhayn–Prescott 1992, Theorem 2): a monotone
Markov kernel on `ℝ` with the splitting condition (from every state, after
`N ≥ 1` steps the state is `≤ c` with probability at least `δ > 0` and `≥ c`
with probability at least `δ`) has an invariant distribution. Uniqueness and
geometric convergence to it are `hopenhayn_prescott`. -/
theorem exists_invariant_of_monotone_mixing (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N)
    {c : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ Kernel.Invariant κ π := by
  have := isMarkovKernel_pow κ N
  have hδ1 : δ ≤ 1 := (hlow 0).trans measureReal_le_one
  set μ : Measure ℝ := Measure.dirac 0
  set r : ℕ → ℝ := fun n => (1 - δ) ^ (n / N)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_pow_div_of_splitting hN hδ hδ1
  have hrnn : ∀ n, 0 ≤ r n := fun n => pow_nonneg (by linarith) _
  have hranti : Antitone r := fun i j hij =>
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.div_le_div_right hij)
  have hprob := isProbabilityMeasure_iterComp κ μ
  set F : ℕ → ℝ → ℝ := fun n x => (iterComp κ μ n).real (Iic x)
  -- the CDFs are uniformly Cauchy
  have hcau : ∀ n k x, |F n x - F (n + k) x| ≤ r n := fun n k x => by
    have := isProbabilityMeasure_iterComp κ μ k
    have h := monotone_contraction hmono hδ1 measurableSet_Iic hlow hup μ (iterComp κ μ k) n
      (IsUpperSet.Ioi x) measurableSet_Ioi
    have := isProbabilityMeasure_iterComp κ (iterComp κ μ k) n
    simp only [F]
    rw [Nat.add_comm, iterComp_add, real_Iic_eq, real_Iic_eq]
    rw [abs_sub_comm] at h ⊢
    calc |1 - (iterComp κ (iterComp κ μ k) n).real (Ioi x) - (1 - (iterComp κ μ n).real (Ioi x))|
        = |(iterComp κ μ n).real (Ioi x) - (iterComp κ (iterComp κ μ k) n).real (Ioi x)| := by
          ring_nf
      _ ≤ r n := by rw [abs_sub_comm]; exact h
  have hcs : ∀ x, CauchySeq fun n => F n x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 hr0).2 ε hε)
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hcau n₀ k x) (hn₀ n₀ le_rfl)
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcs x)
  have hFG : ∀ n x, |F n x - G x| ≤ r n := fun n x => by
    have : Tendsto (fun k => |F n x - F (k + n) x|) atTop (𝓝 |F n x - G x|) :=
      (tendsto_const_nhds.sub ((hG x).comp (tendsto_add_atTop_nat n))).abs
    exact le_of_tendsto' this fun k => by rw [Nat.add_comm]; exact hcau n k x
  -- properties of the limit
  have hFcdf : ∀ n x, F n x = cdf (iterComp κ μ n) x := fun n x => by
    have := hprob n
    exact (cdf_eq_real _ x).symm
  have hGmono : Monotone G := fun x y hxy =>
    le_of_tendsto_of_tendsto' (hG x) (hG y) fun n => by
      rw [hFcdf, hFcdf]; exact monotone_cdf _ hxy
  have hGnn : ∀ x, 0 ≤ G x := fun x =>
    ge_of_tendsto' (hG x) fun n => measureReal_nonneg
  have hGle : ∀ x, G x ≤ 1 := fun x =>
    le_of_tendsto' (hG x) fun n => by have := hprob n; exact measureReal_le_one
  have hGrc : ∀ x, ContinuousWithinAt G (Ici x) x := fun x => by
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 (ε / 3) (by positivity)).exists
    obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.1
      ((cdf (iterComp κ μ n)).right_continuous x) (ε / 3) (by positivity)
    refine ⟨η, hη, fun {y} hy hyx => ?_⟩
    have h1 := hηc hy hyx
    rw [Real.dist_eq, ← hFcdf, ← hFcdf] at h1
    rw [Real.dist_eq]
    have h2 := hFG n y
    have h3 := hFG n x
    calc |G y - G x| = |(G y - F n y) + (F n y - F n x) + (F n x - G x)| := by ring_nf
      _ ≤ |G y - F n y| + |F n y - F n x| + |F n x - G x| := abs_add_three _ _ _
      _ < ε := by rw [abs_sub_comm (G y)]; linarith
  have hGbot : Tendsto G atBot (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => lt_of_lt_of_le ha (hGnn x),
      fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 (a / 2) (by positivity)).exists
    have hb := (tendsto_order.1 (tendsto_cdf_atBot (μ := iterComp κ μ n))).2 (a / 2)
      (by positivity)
    filter_upwards [hb] with x hx
    have := hFG n x
    rw [hFcdf] at this
    have := (abs_le.1 this).1
    linarith
  have hGtop : Tendsto G atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_,
      fun a ha => Eventually.of_forall fun x => lt_of_le_of_lt (hGle x) ha⟩
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 ((1 - a) / 2) (by linarith)).exists
    have hb := (tendsto_order.1 (tendsto_cdf_atTop (μ := iterComp κ μ n))).1 ((1 + a) / 2)
      (by linarith)
    filter_upwards [hb] with x hx
    have := hFG n x
    rw [hFcdf] at this
    have := (abs_le.1 this).2
    linarith
  set S : StieltjesFunction ℝ := ⟨G, hGmono, hGrc⟩
  set π := S.measure
  have hπ : IsProbabilityMeasure π := S.isProbabilityMeasure hGbot hGtop
  have hπIic : ∀ x, π.real (Iic x) = G x := fun x => by
    rw [measureReal_def, StieltjesFunction.measure_Iic S hGbot x, sub_zero,
      ENNReal.toReal_ofReal (hGnn x)]
  -- convergence in the upper-set distance
  have hconv : ∀ n U, IsUpperSet U → |(iterComp κ μ n).real U - π.real U| ≤ r n :=
    fun n U hU => by
      have := hprob n
      refine abs_real_upperSet_le (hrnn n) (fun b => ?_) hU
      have h := hFG n b
      simp only [F] at h
      rw [← hπIic, real_Iic_eq, real_Iic_eq] at h
      rw [abs_sub_comm]
      calc |π.real (Ioi b) - (iterComp κ μ n).real (Ioi b)|
          = |1 - (iterComp κ μ n).real (Ioi b) - (1 - π.real (Ioi b))| := by ring_nf
        _ ≤ r n := h
  -- invariance
  refine ⟨π, hπ, ?_⟩
  have hstep : ∀ n b, |(κ ∘ₘ π).real (Ioi b) - π.real (Ioi b)| ≤ 2 * r n := fun n b => by
    have := hprob n
    have h1 := upperDist_comp_le hmono (fun U hU _ => (hconv n U hU)) (IsUpperSet.Ioi b)
      measurableSet_Ioi (m := 0) (l := 1) zero_le_one (fun _ => measureReal_nonneg)
      (fun x => by rw [zero_add]; exact measureReal_le_one)
    have h2 := hconv (n + 1) _ (IsUpperSet.Ioi b)
    have h3 := hranti (Nat.le_succ n)
    change |(iterComp κ μ (n + 1)).real (Ioi b) - π.real (Ioi b)| ≤ r (n + 1) at h2
    change |(κ ∘ₘ iterComp κ μ n).real (Ioi b) - π.real (Ioi b)| ≤ r (n + 1) at h2
    rw [one_mul] at h1
    calc |(κ ∘ₘ π).real (Ioi b) - π.real (Ioi b)|
        ≤ |(κ ∘ₘ π).real (Ioi b) - (κ ∘ₘ iterComp κ μ n).real (Ioi b)| +
          |(κ ∘ₘ iterComp κ μ n).real (Ioi b) - π.real (Ioi b)| := abs_sub_le _ _ _
      _ ≤ r n + r n := by rw [abs_sub_comm]; linarith
      _ = 2 * r n := by ring
  refine eq_of_real_Ioi fun b => ?_
  have hlim : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by simpa using hr0.const_mul 2
  have h0 : |(κ ∘ₘ π).real (Ioi b) - π.real (Ioi b)| ≤ 0 :=
    ge_of_tendsto' hlim fun n => hstep n b
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- **The Hopenhayn–Prescott theorem on `ℝ`** in the uniform-splitting form of
Bhattacharya–Lee (1988); see the module docstring for how it relates to
Hopenhayn–Prescott's compact-box version. A
monotone Markov kernel on `ℝ` with the splitting condition has a **unique**
invariant distribution `π`, and from every initial distribution `μ` the
distribution after `n` periods is within `(1 - δ)^⌊n/N⌋` of `π` on every
measurable upper set (in particular its CDF converges uniformly; weak
convergence follows but is not stated here). The splitting condition is
uniform in the initial state, so it rules out unboundedly drifting laws such
as a Gaussian AR(1).
(`δ ≤ 1` is implied by the hypotheses and derived in the proof.) -/
theorem hopenhayn_prescott (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure ℝ, (IsProbabilityMeasure π ∧ Kernel.Invariant κ π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → Kernel.Invariant κ π' → π' = π) ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) := by
  have := isMarkovKernel_pow κ N
  have hδ1 : δ ≤ 1 := (hlow 0).trans measureReal_le_one
  obtain ⟨π, hπ, hinv⟩ := exists_invariant_of_monotone_mixing hmono hN hδ hlow hup
  refine ⟨π, ⟨hπ, hinv⟩, fun π' hπ' hinv' => ?_, fun μ hμ n U hU hUm =>
    monotone_convergence hmono measurableSet_Iic hlow hup hinv μ n hU hUm⟩
  refine eq_of_real_Ioi fun b => ?_
  have hr0 := tendsto_pow_div_of_splitting hN hδ hδ1
  have hb : ∀ n, |π'.real (Ioi b) - π.real (Ioi b)| ≤ (1 - δ) ^ (n / N) := fun n => by
    have h := monotone_contraction hmono hδ1 measurableSet_Iic hlow hup π' π n
      (IsUpperSet.Ioi b) measurableSet_Ioi
    rwa [iterComp_of_invariant hinv', iterComp_of_invariant hinv] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hr0 hb))

/-! ### Example: a binary shock -/

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem monotone_clamp01 : Monotone clamp01 := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem measurable_clamp01 : Measurable clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

theorem clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **A binary shock**: next period's state is half of today's state
(clamped to `[0, 1]`) plus `1/2` with probability `1/2`, e.g. wealth that
depreciates by half plus an income draw of `0` or `1/2`. -/
noncomputable def binaryShock : Kernel ℝ ℝ where
  toFun x := (2⁻¹ : ℝ≥0∞) •
    (Measure.dirac (clamp01 x / 2) + Measure.dirac ((clamp01 x + 1) / 2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp only [smul_apply, add_apply, smul_eq_mul]
    exact (((Measure.measurable_coe ht).comp
      (Measure.measurable_dirac.comp (measurable_clamp01.div_const 2))).add
      ((Measure.measurable_coe ht).comp
        (Measure.measurable_dirac.comp ((measurable_clamp01.add_const 1).div_const 2)))).const_mul _

theorem binaryShock_apply (x : ℝ) : binaryShock x = (2⁻¹ : ℝ≥0∞) •
    (Measure.dirac (clamp01 x / 2) + Measure.dirac ((clamp01 x + 1) / 2)) := rfl

theorem binaryShock_real (x : ℝ) {U : Set ℝ} (hU : MeasurableSet U) :
    (binaryShock x).real U =
      2⁻¹ * (U.indicator 1 (clamp01 x / 2) + U.indicator 1 ((clamp01 x + 1) / 2)) := by
  rw [binaryShock_apply, measureReal_def, smul_apply, add_apply, Measure.dirac_apply' _ hU,
    Measure.dirac_apply' _ hU, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_add
      (by simp [indicator]; split_ifs <;> simp) (by simp [indicator]; split_ifs <;> simp)]
  simp [indicator]
  split_ifs <;> simp

instance : IsMarkovKernel binaryShock :=
  ⟨fun x => ⟨by
    rw [binaryShock_apply, smul_apply, add_apply, measure_univ, measure_univ, one_add_one_eq_two,
      smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

theorem binaryShock_monotone : IsMonotoneKernel binaryShock := by
  intro U hU hUm x y hxy
  simp only
  rw [binaryShock_real x hUm, binaryShock_real y hUm]
  have h1 : clamp01 x / 2 ≤ clamp01 y / 2 := by linarith [monotone_clamp01 hxy]
  have h2 : (clamp01 x + 1) / 2 ≤ (clamp01 y + 1) / 2 := by linarith [monotone_clamp01 hxy]
  have m : ∀ a b, a ≤ b → U.indicator (1 : ℝ → ℝ) a ≤ U.indicator 1 b := fun a b hab => by
    by_cases ha : a ∈ U
    · simp [indicator_of_mem ha, indicator_of_mem (hU hab ha)]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have := m _ _ h1
  have := m _ _ h2
  linarith

theorem binaryShock_split (x : ℝ) :
    1 / 2 ≤ ((binaryShock ^ 1) x).real (Iic (1 / 2)) ∧
      1 / 2 ≤ ((binaryShock ^ 1) x).real (Ici (1 / 2)) := by
  rw [pow_one, binaryShock_real x measurableSet_Iic, binaryShock_real x measurableSet_Ici]
  obtain ⟨h0, h1⟩ := clamp01_mem x
  have a1 : clamp01 x / 2 ∈ Iic (1 / 2 : ℝ) := by simp only [mem_Iic]; linarith
  have a2 : (clamp01 x + 1) / 2 ∈ Ici (1 / 2 : ℝ) := by simp only [mem_Ici]; linarith
  rw [indicator_of_mem a1, indicator_of_mem a2]
  have n1 : 0 ≤ (Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (clamp01 x / 2) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have n2 : 0 ≤ (Iic (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) ((clamp01 x + 1) / 2) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [Pi.one_apply]
  constructor <;> linarith

/-- **The binary-shock economy has a unique stationary distribution**, and
from every initial distribution the distribution after `n` periods is within
`(1/2)^n` of it on every measurable upper set. -/
theorem binaryShock_stationary :
    ∃ π : Measure ℝ, (IsProbabilityMeasure π ∧ Kernel.Invariant binaryShock π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → Kernel.Invariant binaryShock π' → π' = π) ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp binaryShock μ n).real U - π.real U| ≤ (1 / 2) ^ n := by
  obtain ⟨π, h1, h2, h3⟩ := hopenhayn_prescott binaryShock_monotone one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (fun x => (binaryShock_split x).1)
    (fun x => (binaryShock_split x).2)
  refine ⟨π, h1, h2, fun μ hμ n U hU hUm => ?_⟩
  have := h3 μ hμ n U hU hUm
  rw [Nat.div_one] at this
  norm_num at this ⊢
  exact this

end Real

end Econ
