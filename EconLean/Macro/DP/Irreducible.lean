/-
# Irreducible finite Markov chains: uniqueness, positivity and Cesàro convergence

Stokey–Lucas ch. 11; Ljungqvist–Sargent ch. 2 (Markov chains) and the lake
model of their search chapters (the application); Norris (1997), *Markov
Chains*, §1.7 (Thms 1.7.6–1.7.7); Levin–Peres–Wilmer, *Markov Chains and
Mixing Times*, Prop. 1.14 and Cor. 1.17 (§1.5), and §1.3 for the lazy chain.

**The economics.** Idiosyncratic shocks in macro models (employment status,
labor productivity) are finite Markov chains. The stationary cross-sectional
distribution of a continuum of agents is an invariant distribution of the
chain. `Macro/DP/MarkovChain.lean` proves existence of one, and uniqueness and
convergence under Doeblin's condition (some power of `Q` strictly positive).
That rules out **periodic** chains, such as a worker who alternates
deterministically between two states, for which `μQⁿ` never converges.
**Irreducibility** alone (every state reachable from every other) is the
natural condition, and with it the time averages converge.

**Results.**
* `IsIrreducible.unique_invariant`: an irreducible stochastic matrix on a
  finite nonempty state space has a **unique** invariant distribution, and
  it puts **strictly positive** mass on every state.
* `IsIrreducible.tendsto_cesaro`, the mean ergodic theorem: from any initial
  distribution `μ`, the **Cesàro averages** `(1/(n+1)) ∑_{k ≤ n} μQᵏ` converge
  to `π`. Equivalently, the *expected* fraction of the first `n + 1` periods
  spent in each state converges to its stationary probability. (The
  sample-path, almost-sure version is Norris Thm 1.10.2; it is
  `MarkovSLLN.strong_law` in `MarkovStrongLaw.lean`.)
* `flip_*`: the two-state flip chain (`flipChain`) is irreducible, has the unique invariant
  `(1/2, 1/2)`, and from `(1, 0)` the sequence `μQⁿ` does **not** converge.
  So Cesàro averaging cannot be dropped.
* `employment_*` (a micro-to-macro bridge): a worker who loses a job with
  probability `s` and finds one with probability `f` (`s, f ∈ (0, 1]`; the
  newly separated cannot find a job in the same period). The unique stationary
  unemployment rate is `u* = s/(s + f)`. Reading the distribution `μQᵗ` as the
  cross-section of a continuum of independent workers (law of large numbers),
  `employment_unemployment_law` gives the lake-model law
  `u_t − u* = (1 − s − f)ᵗ (u_0 − u*)`, so `u_t → u*` whenever `s + f < 2`
  (`employment_tendsto`). Averaging is needed only in the periodic case
  `s = f = 1`, where time-averaged unemployment still converges to `1/2`.

**Method.** The lazy chain `R = (I + Q)/2` has the same invariant
distributions, and `Rᵐ ≥ 2⁻ᵐ Qᵏ` entrywise for `k ≤ m`. So irreducibility
gives a strictly positive power of `R`, and Doeblin's theorem
(`doeblin_pow`) applies to `R`. The Cesàro limit follows from compactness of
the simplex: every limit point `L` of the averages satisfies `LQ = L`.
-/
module

public import EconLean.Macro.DP.MarkovChain
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Econ

open Filter Topology Set Finset Matrix

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- `Q` is **irreducible**: every state reaches every other state with
positive probability in some number of steps. -/
def IsIrreducible (Q : Matrix Z Z ℝ) : Prop := ∀ z z', ∃ n : ℕ, 0 < (Q ^ n) z z'

/-- The **lazy chain** `(I + Q)/2`: stay put with probability `1/2`, else move
according to `Q`. -/
def lazy (Q : Matrix Z Z ℝ) : Matrix Z Z ℝ := (1 / 2 : ℝ) • (1 + Q)

omit [Fintype Z] in
theorem lazy_apply (Q : Matrix Z Z ℝ) (z z' : Z) :
    lazy Q z z' = 1 / 2 * ((1 : Matrix Z Z ℝ) z z' + Q z z') := by
  simp [lazy]

omit [Fintype Z] in
theorem one_apply_nonneg' (z z' : Z) : 0 ≤ (1 : Matrix Z Z ℝ) z z' := by
  by_cases h : z = z' <;> simp [Matrix.one_apply, h]

theorem IsStochastic.lazy {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) : IsStochastic (lazy Q) := by
  refine ⟨fun z z' => ?_, fun z => ?_⟩
  · rw [lazy_apply]
    have := hQ.1 z z'; have := one_apply_nonneg' z z'
    positivity
  · simp only [lazy_apply, ← mul_sum, sum_add_distrib, hQ.2 z]
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num

/-- The lazy chain has exactly the invariant distributions of `Q`. -/
theorem isInvariant_lazy_iff {Q : Matrix Z Z ℝ} {π : Z → ℝ} :
    IsInvariant (lazy Q) π ↔ IsInvariant Q π := by
  unfold IsInvariant
  have e : π ᵥ* lazy Q = (1 / 2 : ℝ) • (π + π ᵥ* Q) := by
    rw [lazy, vecMul_smul, vecMul_add, vecMul_one]
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    ext z
    have := congrFun h2 z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- `Rᵐ ≥ 2⁻ᵐ Qᵏ` entrywise for `k ≤ m`, where `R` is the lazy chain. -/
theorem lazy_pow_ge {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) :
    ∀ m k : ℕ, k ≤ m → ∀ z z', (1 / 2 : ℝ) ^ m * (Q ^ k) z z' ≤ (lazy Q ^ m) z z' := by
  have hL := hQ.lazy
  intro m
  induction m with
  | zero =>
    intro k hk z z'
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    intro k hk z z'
    rw [pow_succ (lazy Q) m, Matrix.mul_apply]
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · -- stay put in the last step
      have h1 := ih k (by omega) z z'
      have hdiag : 1 / 2 ≤ lazy Q z' z' := by
        rw [lazy_apply, Matrix.one_apply_eq]; have := hQ.1 z' z'; linarith
      have hnn : 0 ≤ (lazy Q ^ m) z z' := (hL.pow m).1 z z'
      calc (1 / 2 : ℝ) ^ (m + 1) * (Q ^ k) z z' = (1 / 2) ^ m * (Q ^ k) z z' * (1 / 2) := by ring
        _ ≤ (lazy Q ^ m) z z' * (1 / 2) := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ (lazy Q ^ m) z z' * lazy Q z' z' := mul_le_mul_of_nonneg_left hdiag hnn
        _ ≤ ∑ j, (lazy Q ^ m) z j * lazy Q j z' :=
          single_le_sum (f := fun j => (lazy Q ^ m) z j * lazy Q j z')
            (fun j _ => mul_nonneg ((hL.pow m).1 z j) (hL.1 j z')) (mem_univ z')
    · obtain rfl : k = m + 1 := by omega
      rw [pow_succ Q m, Matrix.mul_apply, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h1 := ih m le_rfl z j
      have h2 : 1 / 2 * Q j z' ≤ lazy Q j z' := by
        rw [lazy_apply]; have := one_apply_nonneg' j z'; nlinarith
      have hq : 0 ≤ (Q ^ m) z j := (hQ.pow m).1 z j
      calc (1 / 2 : ℝ) ^ (m + 1) * ((Q ^ m) z j * Q j z')
          = ((1 / 2) ^ m * (Q ^ m) z j) * (1 / 2 * Q j z') := by ring
        _ ≤ (lazy Q ^ m) z j * lazy Q j z' :=
          mul_le_mul h1 h2 (by have := hQ.1 j z'; positivity) ((hL.pow m).1 z j)

/-- An irreducible chain's lazy version has a power with all entries at least
some `ε > 0`. -/
theorem IsIrreducible.exists_pos_pow_lazy [Nonempty Z] {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q)
    (hirr : IsIrreducible Q) : ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ z z', ε ≤ (lazy Q ^ N) z z' := by
  choose n hn using hirr
  have hne : (univ : Finset (Z × Z)).Nonempty := univ_nonempty
  set N := univ.sup (fun p : Z × Z => n p.1 p.2) with hN
  set m := univ.inf' hne (fun p : Z × Z => (Q ^ n p.1 p.2) p.1 p.2) with hm
  have hmpos : 0 < m := (lt_inf'_iff hne).2 fun p _ => hn p.1 p.2
  refine ⟨N, (1 / 2) ^ N * m, by positivity, fun z z' => ?_⟩
  have hle : n z z' ≤ N := le_sup (f := fun p : Z × Z => n p.1 p.2) (mem_univ (z, z'))
  have hmle : m ≤ (Q ^ n z z') z z' := inf'_le (fun p : Z × Z => (Q ^ n p.1 p.2) p.1 p.2)
    (mem_univ (z, z'))
  calc (1 / 2 : ℝ) ^ N * m ≤ (1 / 2) ^ N * (Q ^ n z z') z z' :=
        mul_le_mul_of_nonneg_left hmle (by positivity)
    _ ≤ (lazy Q ^ N) z z' := lazy_pow_ge hQ N _ hle z z'

/-- **Irreducible chains have a unique, strictly positive invariant
distribution.** -/
theorem IsIrreducible.unique_invariant [Nonempty Z] {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q)
    (hirr : IsIrreducible Q) :
    ∃ π, IsInvariant Q π ∧ (∀ π', IsInvariant Q π' → π' = π) ∧ ∀ z, 0 < π z := by
  obtain ⟨N, ε, hε, hN⟩ := hirr.exists_pos_pow_lazy hQ
  obtain ⟨π, hπ, huniq, -⟩ := doeblin_pow hQ.lazy hε hN
  refine ⟨π, isInvariant_lazy_iff.1 hπ, fun π' h => huniq π' (isInvariant_lazy_iff.2 h),
    fun z' => ?_⟩
  have hinv := congrFun (hπ.pow N).2 z'
  rw [vecMul_apply'] at hinv
  calc 0 < ε := hε
    _ = ∑ z, π z * ε := by rw [← sum_mul, hπ.1.2, one_mul]
    _ ≤ ∑ z, π z * (lazy Q ^ N) z z' :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hN z z') (hπ.1.1 z)
    _ = π z' := hinv

/-! ### Cesàro averages -/

/-- The **Cesàro average** of the first `n + 1` distributions `μ, μQ, …, μQⁿ`. -/
noncomputable def cesaroAvg (Q : Matrix Z Z ℝ) (μ : Z → ℝ) (n : ℕ) : Z → ℝ :=
  (1 / ((n : ℝ) + 1)) • ∑ k ∈ range (n + 1), μ ᵥ* (Q ^ k)

omit [DecidableEq Z] in
theorem le_one_of_mem_distributions {μ : Z → ℝ} (hμ : μ ∈ Distributions Z) (z : Z) : μ z ≤ 1 := by
  rw [← hμ.2]
  exact single_le_sum (fun z _ => hμ.1 z) (mem_univ z)

theorem cesaroAvg_mem {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) {μ : Z → ℝ}
    (hμ : μ ∈ Distributions Z) (n : ℕ) : cesaroAvg Q μ n ∈ Distributions Z := by
  refine ⟨fun z => ?_, ?_⟩
  · simp only [cesaroAvg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ => (hQ.pow_vecMul_mem hμ k).1 z)
  · simp only [cesaroAvg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
    rw [Finset.sum_comm]
    simp only [(hQ.pow_vecMul_mem hμ _).2, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp

/-- The Cesàro averages are almost invariant: `A_n Q − A_n = (μQⁿ⁺¹ − μ)/(n+1)`. -/
theorem cesaroAvg_drift (Q : Matrix Z Z ℝ) (μ : Z → ℝ) (n : ℕ) :
    cesaroAvg Q μ n ᵥ* Q - cesaroAvg Q μ n = (1 / ((n : ℝ) + 1)) • (μ ᵥ* (Q ^ (n + 1)) - μ) := by
  simp only [cesaroAvg, smul_vecMul, sum_vecMul, vecMul_vecMul, ← pow_succ]
  rw [← smul_sub, ← sum_sub_distrib, sum_range_sub (fun k => μ ᵥ* (Q ^ k))]
  simp

theorem tendsto_cesaroAvg_drift {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q) {μ : Z → ℝ}
    (hμ : μ ∈ Distributions Z) :
    Tendsto (fun n => cesaroAvg Q μ n ᵥ* Q - cesaroAvg Q μ n) atTop (𝓝 0) := by
  simp_rw [cesaroAvg_drift]
  rw [tendsto_pi_nhds]
  intro z
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hQ.pow_vecMul_mem hμ (n + 1)).1 z
  have h2 := le_one_of_mem_distributions (hQ.pow_vecMul_mem hμ (n + 1)) z
  have h3 := hμ.1 z
  have h4 := le_one_of_mem_distributions hμ z
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have : |(μ ᵥ* (Q ^ (n + 1))) z - μ z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc 1 / ((n : ℝ) + 1) * |(μ ᵥ* (Q ^ (n + 1))) z - μ z| ≤ 1 / ((n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 / ((n : ℝ) + 1) := mul_one _

/-- **Mean ergodic theorem for irreducible finite chains.** From any initial
distribution, the Cesàro averages `(1/(n+1)) ∑_{k ≤ n} μQᵏ` converge to the
unique invariant distribution. -/
theorem IsIrreducible.tendsto_cesaro [Nonempty Z] {Q : Matrix Z Z ℝ} (hQ : IsStochastic Q)
    (hirr : IsIrreducible Q) {π : Z → ℝ} (hπ : IsInvariant Q π) {μ : Z → ℝ}
    (hμ : μ ∈ Distributions Z) : Tendsto (cesaroAvg Q μ) atTop (𝓝 π) := by
  obtain ⟨π₀, -, huniq, -⟩ := hirr.unique_invariant hQ
  have hπ0 := huniq π hπ
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨L, hL, φ, hφ, hlim⟩ := isCompact_distributions.tendsto_subseq
    (x := fun n => cesaroAvg Q μ (ns n)) (fun n => cesaroAvg_mem hQ hμ _)
  refine ⟨φ, ?_⟩
  have hLinv : IsInvariant Q L := by
    refine ⟨hL, ?_⟩
    have h1 : Tendsto (fun n => cesaroAvg Q μ (ns (φ n)) ᵥ* Q - cesaroAvg Q μ (ns (φ n))) atTop
        (𝓝 0) := (tendsto_cesaroAvg_drift hQ hμ).comp (hns.comp hφ.tendsto_atTop)
    have hcont : Continuous fun v : Z → ℝ => v ᵥ* Q - v :=
      (continuous_id.matrix_vecMul continuous_const).sub continuous_id
    have h2 : Tendsto (fun n => cesaroAvg Q μ (ns (φ n)) ᵥ* Q - cesaroAvg Q μ (ns (φ n))) atTop
        (𝓝 (L ᵥ* Q - L)) := (hcont.tendsto L).comp hlim
    exact sub_eq_zero.mp (tendsto_nhds_unique h2 h1)
  rw [hπ0, ← huniq L hLinv]
  exact hlim

/-! ### A periodic chain: Cesàro averaging is needed -/

/-- The two-state **flip** chain: move to the other state every period. -/
def flipChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem flip_isStochastic : IsStochastic flipChain := by
  refine ⟨fun z z' => ?_, fun z => ?_⟩ <;> fin_cases z <;> try fin_cases z'
  all_goals simp [flipChain, Fin.sum_univ_two]

theorem flip_sq : flipChain ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipChain, sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem flip_isIrreducible : IsIrreducible flipChain := by
  intro z z'
  by_cases h : z = z'
  · exact ⟨0, by simp [h]⟩
  · refine ⟨1, ?_⟩
    fin_cases z <;> fin_cases z' <;> simp_all [flipChain]

/-- The flip chain's unique invariant distribution is `(1/2, 1/2)`. -/
theorem flip_invariant : IsInvariant flipChain ![1 / 2, 1 / 2] ∧
    ∀ π', IsInvariant flipChain π' → π' = ![1 / 2, 1 / 2] := by
  have hinv : IsInvariant flipChain ![1 / 2, 1 / 2] := by
    refine ⟨⟨fun z => by fin_cases z <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩
    ext z
    fin_cases z <;> simp [flipChain, vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨π, hπ, huniq, -⟩ := flip_isIrreducible.unique_invariant flip_isStochastic
  refine ⟨hinv, fun π' h => ?_⟩
  rw [huniq π' h, huniq _ hinv]

/-- **Without averaging, convergence fails**: from `(1, 0)` the flip chain's
distribution alternates and converges to nothing, although the Cesàro
averages converge to `(1/2, 1/2)`. -/
theorem flip_not_tendsto :
    (∀ v, ¬Tendsto (fun n => ![(1 : ℝ), 0] ᵥ* (flipChain ^ n)) atTop (𝓝 v)) ∧
      Tendsto (cesaroAvg flipChain ![1, 0]) atTop (𝓝 ![1 / 2, 1 / 2]) := by
  have heven : ∀ n, ![(1 : ℝ), 0] ᵥ* (flipChain ^ (2 * n)) = ![1, 0] := fun n => by
    rw [pow_mul, flip_sq, one_pow, vecMul_one]
  have hodd : ∀ n, ![(1 : ℝ), 0] ᵥ* (flipChain ^ (2 * n + 1)) = ![0, 1] := fun n => by
    rw [pow_succ, pow_mul, flip_sq, one_pow, one_mul]
    ext z
    fin_cases z <;> simp [flipChain, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨fun v hv => ?_, ?_⟩
  · have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have h3 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have e1 := tendsto_nhds_unique (hv.comp h2) (by
      simp only [Function.comp_def, heven]; exact tendsto_const_nhds)
    have e2 := tendsto_nhds_unique (hv.comp h3) (by
      simp only [Function.comp_def, hodd]; exact tendsto_const_nhds)
    have := congrFun (e1.symm.trans e2) 0
    simp at this
  · exact flip_isIrreducible.tendsto_cesaro flip_isStochastic flip_invariant.1
      ⟨fun z => by fin_cases z <;> norm_num, by simp [Fin.sum_univ_two]⟩

/-! ### Application: the stationary unemployment rate -/

/-- The **employment chain**: state `0` employed, `1` unemployed; jobs are
lost with probability `s` and found with probability `f`. -/
def employment (s f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - s, s; f, 1 - f]

/-- The stationary distribution: employment rate `f/(s+f)`, unemployment rate
`s/(s+f)`. -/
noncomputable def employmentDist (s f : ℝ) : Fin 2 → ℝ := ![f / (s + f), s / (s + f)]

theorem employment_isStochastic {s f : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hf : 0 ≤ f)
    (hf1 : f ≤ 1) : IsStochastic (employment s f) := by
  refine ⟨fun z z' => ?_, fun z => ?_⟩ <;> fin_cases z <;> try fin_cases z'
  all_goals simp [employment, Fin.sum_univ_two]
  all_goals linarith

theorem employment_isIrreducible {s f : ℝ} (hs : 0 < s) (hf : 0 < f) :
    IsIrreducible (employment s f) := by
  intro z z'
  by_cases h : z = z'
  · exact ⟨0, by simp [h]⟩
  · refine ⟨1, ?_⟩
    fin_cases z <;> fin_cases z' <;> simp_all [employment]

/-- **The stationary unemployment rate.** With separation probability `s` and
job-finding probability `f` in `(0, 1]`, the unique invariant distribution of
employment status is `(f/(s+f), s/(s+f))`. From any initial cross-section, the
time-averaged distribution converges to it (reading `μQᵗ` as the cross-section
of a continuum of workers; see the module docstring). -/
theorem employment_stationary {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1) :
    IsInvariant (employment s f) (employmentDist s f) ∧
      (∀ π', IsInvariant (employment s f) π' → π' = employmentDist s f) ∧
      ∀ μ ∈ Distributions (Fin 2),
        Tendsto (cesaroAvg (employment s f) μ) atTop (𝓝 (employmentDist s f)) := by
  have hsf : 0 < s + f := by linarith
  have hQ := employment_isStochastic hs.le hs1 hf.le hf1
  have hirr := employment_isIrreducible hs hf
  have hinv : IsInvariant (employment s f) (employmentDist s f) := by
    refine ⟨⟨fun z => by fin_cases z <;> simp [employmentDist] <;> positivity, ?_⟩, ?_⟩
    · simp [employmentDist, Fin.sum_univ_two]; field_simp; ring
    · ext z
      fin_cases z <;> simp [employment, employmentDist, vecMul, dotProduct, Fin.sum_univ_two] <;>
        field_simp <;> ring
  obtain ⟨π, -, huniq, -⟩ := hirr.unique_invariant hQ
  refine ⟨hinv, fun π' h => by rw [huniq π' h, huniq _ hinv], fun μ hμ =>
    hirr.tendsto_cesaro hQ hinv hμ⟩

/-- **The lake-model law of motion.** The unemployment rate `u_t` of the
cross-section `μQᵗ` satisfies `u_t − u* = (1 − s − f)ᵗ (u_0 − u*)` with
`u* = s/(s + f)`. -/
theorem employment_unemployment_law {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f)
    (hf1 : f ≤ 1) {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) (n : ℕ) :
    (μ ᵥ* (employment s f ^ n)) 1 - s / (s + f) = (1 - s - f) ^ n * (μ 1 - s / (s + f)) := by
  have hQ := employment_isStochastic hs.le hs1 hf.le hf1
  have hsf : 0 < s + f := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := (hQ.pow_vecMul_mem hμ n).2
    simp only [Fin.sum_univ_two] at hd
    rw [pow_succ, ← vecMul_vecMul]
    have e : ((μ ᵥ* (employment s f ^ n)) ᵥ* employment s f) 1 =
        (μ ᵥ* (employment s f ^ n)) 0 * s + (μ ᵥ* (employment s f ^ n)) 1 * (1 - f) := by
      simp [employment, vecMul, dotProduct, Fin.sum_univ_two]
    rw [e, pow_succ]
    have h0 : (μ ᵥ* (employment s f ^ n)) 0 = 1 - (μ ᵥ* (employment s f ^ n)) 1 := by linarith
    rw [h0]
    have key : s / (s + f) = s + s / (s + f) * (1 - s - f) := by field_simp; ring
    calc (1 - (μ ᵥ* (employment s f ^ n)) 1) * s + (μ ᵥ* (employment s f ^ n)) 1 * (1 - f) -
          s / (s + f)
        = ((μ ᵥ* (employment s f ^ n)) 1 - s / (s + f)) * (1 - s - f) := by
          rw [key]; ring_nf; field_simp; ring
      _ = (1 - s - f) ^ n * (1 - s - f) * (μ 1 - s / (s + f)) := by rw [ih]; ring

/-- **Convergence without averaging** whenever `s + f < 2`: the cross-section
converges to the stationary distribution (geometrically at rate `|1 − s − f|`,
by `employment_unemployment_law`). -/
theorem employment_tendsto {s f : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1)
    (h2 : s + f < 2) {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    Tendsto (fun n => μ ᵥ* (employment s f ^ n)) atTop (𝓝 (employmentDist s f)) := by
  have hQ := employment_isStochastic hs.le hs1 hf.le hf1
  have hsf : 0 < s + f := by linarith
  have hr : |1 - s - f| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hgeo : Tendsto (fun n => (1 - s - f) ^ n * (μ 1 - s / (s + f))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (μ 1 - s / (s + f))
  have h1 : Tendsto (fun n => (μ ᵥ* (employment s f ^ n)) 1) atTop (𝓝 (s / (s + f))) := by
    have := hgeo.add_const (s / (s + f))
    simp only [zero_add] at this
    refine this.congr fun n => ?_
    rw [← employment_unemployment_law hs hs1 hf hf1 hμ n]; ring
  rw [tendsto_pi_nhds]
  intro z
  fin_cases z
  · have h0 : ∀ n, (μ ᵥ* (employment s f ^ n)) 0 = 1 - (μ ᵥ* (employment s f ^ n)) 1 := by
      intro n
      have hd := (hQ.pow_vecMul_mem hμ n).2
      simp only [Fin.sum_univ_two] at hd
      linarith
    simp only [Fin.zero_eta, Fin.isValue, employmentDist, Matrix.cons_val_zero]
    have : f / (s + f) = 1 - s / (s + f) := by field_simp; ring
    rw [this]
    exact (h1.const_sub 1).congr fun n => (h0 n).symm
  · simpa [employmentDist] using h1

end Econ
