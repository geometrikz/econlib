/-
# The strong law of large numbers for finite Markov chains

Norris, *Markov Chains*, Theorem 1.10.2 (ergodic theorem);
Meyn and Tweedie, *Markov Chains and Stochastic Stability*, Theorem 17.0.1;
Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, Section 2.2
(ergodicity of finite chains).

**The economics.** In heterogeneous-agent macro (Bewley/Huggett/Aiyagari, the
lake model) each household's idiosyncratic state follows a Markov chain, and
the model is calibrated by equating the **time average** of a single
household's history to the **cross-sectional average** under the stationary
distribution. `Macro/DP/MarkovLLN.lean` proved this in mean square and in
probability. Here we prove it **path by path**: with probability one, a single
infinite history has time averages converging to `π · f`.

**The infinite-path measure.** `pathMeasure hQ μ` is the law of the whole
trajectory `(X₀, X₁, …)` on `ℕ → Z`, built with Mathlib's Ionescu-Tulcea
theorem (`Kernel.trajMeasure`) from `X₀ ∼ μ` and the transition kernel
"draw `X_{n+1}` from row `X_n` of `Q`" (`stepKernel`).
* `integral_pre`: for every functional `g` of `(X₀, …, Xₙ)`,
  `∫ g dP = Ex Q μ n g`, the finite path expectation of `MarkovLLN`.
* `pathMeasure_cylinder`: `P(X₀ = x₀, …, Xₙ = xₙ) = μ(x₀) Q(x₀,x₁) ⋯ Q(x_{n−1},xₙ)`,
  so `pathMeasure` is the Markov chain (by the π-λ theorem these probabilities
  determine the measure; that uniqueness is not formalized here).

**Results.**
* `ex_mart_four`: for bounded `u`, the Poisson martingale has
  `E Mₙ⁴ ≤ C (n+1)²`, uniformly in `μ`.
* `lln_four`, `tail_four`: `E(time average − π·f)⁴ ≤ C/(n+1)²` and hence
  `P(|time average − π·f| ≥ δ) ≤ C/(δ⁴ (n+1)²)`, uniformly in `μ`.
* `strong_law`: for `Q` irreducible with invariant `π`, every `f` and every
  initial `μ`, almost surely `(1/(n+1)) Σ_{t ≤ n} f(X_t) → π · f`.
  Proof: the tail bounds are summable, so Borel–Cantelli applies.
* `employment_strong_law`: almost every worker's long-run unemployment
  frequency is `s/(s + φ)`, the stationary unemployment rate.

**Deviations.** Finite state space only. Measurability is with respect to a
discrete `σ`-algebra on `Z` (`MeasurableSingletonClass`). Irreducibility
(not aperiodicity) is assumed, which is what the law of large numbers needs.
-/
module

public import EconLean.Macro.DP.MarkovLLN
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

namespace Econ
namespace MarkovSLLN

open Filter Topology Finset Matrix Econ.MarkovLLN

variable {Z : Type*} [Fintype Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}

/-! ### Fourth moments on finite paths -/

/-- Integrating out the last state, for a general functional. -/
theorem ex_succ (n : ℕ) (F : (Fin (n + 2) → Z) → ℝ) :
    Ex Q μ (n + 1) F = Ex Q μ n (fun y => ∑ w, Q (y (Fin.last n)) w * F (Fin.snoc y w)) := by
  unfold Ex
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [pathProb, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- One step of the martingale: conditional fourth-moment bound. -/
theorem step_bound (hQ : IsStochastic Q) {u : Z → ℝ} {K : ℝ} (hK : ∀ z, |u z| ≤ K) (z : Z)
    (m : ℝ) :
    ∑ w, Q z w * (m + (u w - (Q *ᵥ u) z)) ^ 4 ≤
      m ^ 4 + (24 * K ^ 2 + 16 * K ^ 3) * m ^ 2 + (16 * K ^ 3 + 16 * K ^ 4) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK z)
  have hd : ∀ w, |u w - (Q *ᵥ u) z| ≤ 2 * K := fun w => by
    have := abs_mulVec_le hQ hK z
    calc |u w - (Q *ᵥ u) z| ≤ |u w| + |(Q *ᵥ u) z| := abs_sub _ _
      _ ≤ 2 * K := by linarith [hK w]
  have hcen : ∑ w, Q z w * (u w - (Q *ᵥ u) z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQ.2 z, one_mul]
    simp [mulVec, dotProduct]
  have hpt : ∀ w, Q z w * (m + (u w - (Q *ᵥ u) z)) ^ 4 ≤
      Q z w * (m ^ 4 + (24 * K ^ 2 + 16 * K ^ 3) * m ^ 2 + (16 * K ^ 3 + 16 * K ^ 4)) +
        4 * m ^ 3 * (Q z w * (u w - (Q *ᵥ u) z)) := by
    intro w
    set d := u w - (Q *ᵥ u) z
    have h1 : |d| ≤ 2 * K := hd w
    have hd2 : d ^ 2 ≤ 4 * K ^ 2 := by
      have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2; nlinarith
    have hm : |m| ≤ (1 + m ^ 2) / 2 := by
      rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (m - 1), sq_nonneg (m + 1)]
    have hmd3 : 4 * m * d ^ 3 ≤ 32 * K ^ 3 * |m| := by
      have : |4 * m * d ^ 3| ≤ 32 * K ^ 3 * |m| := by
        rw [abs_mul, abs_mul, abs_pow]
        have hd3 : |d| ^ 3 ≤ (2 * K) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
        have : |(4 : ℝ)| = 4 := by norm_num
        rw [this]
        nlinarith [abs_nonneg m, abs_nonneg d]
      exact (le_abs_self _).trans this
    have hd4 : d ^ 4 ≤ 16 * K ^ 4 := by
      have : d ^ 4 = (d ^ 2) ^ 2 := by ring
      rw [this]
      have := pow_le_pow_left₀ (sq_nonneg d) hd2 2
      nlinarith
    have key : (m + d) ^ 4 ≤ m ^ 4 + (24 * K ^ 2 + 16 * K ^ 3) * m ^ 2 + (16 * K ^ 3 + 16 * K ^ 4) +
        4 * m ^ 3 * d := by
      have e : (m + d) ^ 4 = m ^ 4 + 4 * m ^ 3 * d + 6 * m ^ 2 * d ^ 2 + 4 * m * d ^ 3 + d ^ 4 := by
        ring
      have h6 : 6 * m ^ 2 * d ^ 2 ≤ 24 * K ^ 2 * m ^ 2 := by nlinarith [sq_nonneg m]
      have hK3 : 0 ≤ K ^ 3 := pow_nonneg hK0 3
      have h32 : 32 * K ^ 3 * |m| ≤ 16 * K ^ 3 * m ^ 2 + 16 * K ^ 3 := by nlinarith
      nlinarith
    have hq := hQ.1 z w
    nlinarith [mul_le_mul_of_nonneg_left key hq]
  calc ∑ w, Q z w * (m + (u w - (Q *ᵥ u) z)) ^ 4
      ≤ ∑ w, (Q z w * (m ^ 4 + (24 * K ^ 2 + 16 * K ^ 3) * m ^ 2 + (16 * K ^ 3 + 16 * K ^ 4)) +
          4 * m ^ 3 * (Q z w * (u w - (Q *ᵥ u) z))) := Finset.sum_le_sum fun w _ => hpt w
    _ = m ^ 4 + (24 * K ^ 2 + 16 * K ^ 3) * m ^ 2 + (16 * K ^ 3 + 16 * K ^ 4) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hQ.2 z, one_mul, ← Finset.mul_sum, hcen,
        mul_zero, add_zero]

/-- **Fourth moment of the martingale**: for `|u| ≤ K`, `E Mₙ⁴ ≤ C (n + 1)²`
with `C` depending only on `K` (uniform in `μ`). -/
theorem ex_mart_four (hQ : IsStochastic Q) {u : Z → ℝ} {K : ℝ}
    (hK : ∀ z, |u z| ≤ K) (hK0 : 0 ≤ K) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n,
      Ex Q μ n (fun x => mart Q u n x ^ 4) ≤ C * ((n : ℝ) + 1) ^ 2 := by
  set A := 24 * K ^ 2 + 16 * K ^ 3
  set B := 16 * K ^ 3 + 16 * K ^ 4
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨A * (4 * K ^ 2) + B, fun μ hμ n => ?_⟩
  induction n with
  | zero => simp [mart, Ex]; positivity
  | succ n ih =>
    rw [ex_succ]
    have hstep : ∀ y : Fin (n + 1) → Z,
        ∑ w, Q (y (Fin.last n)) w * mart Q u (n + 1) (Fin.snoc y w) ^ 4 ≤
          mart Q u n y ^ 4 + A * mart Q u n y ^ 2 + B := by
      intro y
      have := step_bound hQ hK (y (Fin.last n)) (mart Q u n y)
      convert this using 3 with w
      simp only [mart, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
    have h2 := ex_mart_sq hQ hμ hK n
    calc Ex Q μ n (fun y => ∑ w, Q (y (Fin.last n)) w * mart Q u (n + 1) (Fin.snoc y w) ^ 4)
        ≤ Ex Q μ n (fun y => mart Q u n y ^ 4 + A * mart Q u n y ^ 2 + B) := ex_mono hQ hμ hstep
      _ = Ex Q μ n (fun y => mart Q u n y ^ 4) + A * Ex Q μ n (fun y => mart Q u n y ^ 2) + B := by
        rw [ex_add, ex_add, ex_smul, ex_const hQ hμ]
      _ ≤ (A * (4 * K ^ 2) + B) * ((n : ℝ) + 1) ^ 2 + A * (4 * K ^ 2 * n) + B := by
        gcongr
      _ ≤ (A * (4 * K ^ 2) + B) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have : 0 ≤ A * (4 * K ^ 2) := by positivity
        nlinarith

variable [DecidableEq Z]

/-- **The ergodic theorem in fourth mean, with a rate.** For an irreducible
stochastic `Q` with invariant `π` and any `f`, there is `C` such that from every
initial distribution, `E_μ[(time average of f − π · f)⁴] ≤ C/(n + 1)²`. -/
theorem lln_four (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ,
      Ex Q μ n (fun x => (timeAvg f n x - π ⬝ᵥ f) ^ 4) ≤ C / ((n : ℝ) + 1) ^ 2 := by
  set c := π ⬝ᵥ f
  have hg : π ⬝ᵥ (f - fun _ => c) = 0 := by
    rw [dotProduct_sub]
    have : π ⬝ᵥ (fun _ => c) = c := by
      simp [dotProduct, ← Finset.sum_mul, hπ.1.2]
    rw [this, sub_self]
  obtain ⟨u, hu⟩ := poisson_exists hQ hirr hπ hg
  set K := ∑ z, |u z|
  have hK : ∀ z, |u z| ≤ K := fun z =>
    Finset.single_le_sum (f := fun z => |u z|) (fun z _ => abs_nonneg _) (Finset.mem_univ z)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun z _ => abs_nonneg _
  obtain ⟨C, hC⟩ := ex_mart_four hQ hK hK0
  refine ⟨128 * K ^ 4 + 8 * C, fun μ hμ n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hdev : ∀ x, timeAvg f n x - c =
      (1 / ((n : ℝ) + 1)) * (u (x 0) - (Q *ᵥ u) (x (Fin.last n)) + mart Q u n x) := by
    intro x
    rw [← pathSum_eq, hu]
    simp only [timeAvg, pathSum, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hbound : ∀ x, (timeAvg f n x - c) ^ 4 ≤
      (1 / ((n : ℝ) + 1)) ^ 4 * (128 * K ^ 4 + 8 * mart Q u n x ^ 4) := by
    intro x
    rw [hdev, mul_pow]
    gcongr
    set B := u (x 0) - (Q *ᵥ u) (x (Fin.last n))
    set M := mart Q u n x
    have hB : |B| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hK (x 0), abs_mulVec_le hQ hK (x (Fin.last n))])
    have hB4 : B ^ 4 ≤ 16 * K ^ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg B) hB 4
      rw [pow_abs, abs_of_nonneg (by positivity)] at h
      nlinarith
    have hsum : (B + M) ^ 4 ≤ 8 * (B ^ 4 + M ^ 4) := by
      nlinarith [sq_nonneg (B - M), sq_nonneg (B + M), sq_nonneg (B ^ 2 - M ^ 2),
        mul_nonneg (sq_nonneg (B - M)) (sq_nonneg (B + M)),
        mul_nonneg (sq_nonneg (B - M)) (add_nonneg (sq_nonneg B) (sq_nonneg M))]
    nlinarith
  calc Ex Q μ n (fun x => (timeAvg f n x - c) ^ 4)
      ≤ Ex Q μ n (fun x => (1 / ((n : ℝ) + 1)) ^ 4 * (128 * K ^ 4 + 8 * mart Q u n x ^ 4)) :=
        ex_mono hQ hμ hbound
    _ = (1 / ((n : ℝ) + 1)) ^ 4 *
          (128 * K ^ 4 + 8 * Ex Q μ n (fun x => mart Q u n x ^ 4)) := by
        rw [ex_smul, ex_add, ex_const hQ hμ, ex_smul]
    _ ≤ (1 / ((n : ℝ) + 1)) ^ 4 * (128 * K ^ 4 + 8 * (C * ((n : ℝ) + 1) ^ 2)) := by
        gcongr; exact hC μ hμ n
    _ ≤ (128 * K ^ 4 + 8 * C) / ((n : ℝ) + 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hK4 : 0 ≤ 128 * K ^ 4 := by positivity
        rw [div_pow, one_pow, show ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 by ring]
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h1 hK4]

/-- **Tail bound of order `1/n²`**, uniform in the initial distribution. -/
theorem tail_four (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ, ∀ δ > 0,
      Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) ≤
        C / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨C, hC⟩ := lln_four hQ hirr hπ f
  refine ⟨C, fun μ hμ n δ hδ => ?_⟩
  rw [show C / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) = C / ((n : ℝ) + 1) ^ 2 / δ ^ 4 by
    rw [div_div, mul_comm]]
  rw [le_div_iff₀ (by positivity)]
  calc Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) * δ ^ 4
      = Ex Q μ n (fun x => δ ^ 4 * if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) := by
        rw [ex_smul, mul_comm]
    _ ≤ Ex Q μ n (fun x => (timeAvg f n x - π ⬝ᵥ f) ^ 4) := by
        refine ex_mono hQ hμ fun x => ?_
        split_ifs with h
        · rw [mul_one, show (timeAvg f n x - π ⬝ᵥ f) ^ 4 = |timeAvg f n x - π ⬝ᵥ f| ^ 4 by
            rw [pow_abs, abs_of_nonneg (by positivity)]]
          exact pow_le_pow_left₀ hδ.le h 4
        · rw [mul_zero]; positivity
    _ ≤ C / ((n : ℝ) + 1) ^ 2 := hC μ hμ n

/-! ### The path measure on infinite trajectories -/

section PathMeasure

open MeasureTheory ProbabilityTheory Preorder

variable [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- A probability vector `ν` as a measure on `Z`. -/
def toMeasure (ν : Z → ℝ) : Measure Z := ∑ z, ENNReal.ofReal (ν z) • Measure.dirac z

omit [DecidableEq Z] [MeasurableSingletonClass Z] in
theorem toMeasure_univ (ν : Z → ℝ) : toMeasure ν Set.univ = ∑ z, ENNReal.ofReal (ν z) := by
  simp [toMeasure]

omit [DecidableEq Z] in
instance (ν : Z → ℝ) : IsFiniteMeasure (toMeasure ν) :=
  ⟨by rw [toMeasure_univ]; exact ENNReal.sum_lt_top.2 fun z _ => ENNReal.ofReal_lt_top⟩

omit [DecidableEq Z] [MeasurableSingletonClass Z] in
theorem isProbabilityMeasure_toMeasure {ν : Z → ℝ} (hν : ν ∈ Distributions Z) :
    IsProbabilityMeasure (toMeasure ν) :=
  ⟨by rw [toMeasure_univ, ← ENNReal.ofReal_sum_of_nonneg fun z _ => hν.1 z, hν.2,
    ENNReal.ofReal_one]⟩

omit [DecidableEq Z] in
theorem toMeasure_real_singleton {ν : Z → ℝ} (hν : ∀ z, 0 ≤ ν z) (z : Z) :
    (toMeasure ν).real {z} = ν z := by
  rw [measureReal_def]
  simp only [toMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z (fun w _ hw => by
    rw [Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_of_notMem
      (by simpa using hw), mul_zero]) (by simp)]
  simp only [Measure.dirac_apply_of_mem (Set.mem_singleton z), mul_one]
  exact ENNReal.toReal_ofReal (hν z)

omit [DecidableEq Z] in
theorem integral_toMeasure {ν : Z → ℝ} (hν : ∀ z, 0 ≤ ν z) (h : Z → ℝ) :
    ∫ z, h z ∂(toMeasure ν) = ∑ z, ν z * h z := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [toMeasure_real_singleton hν, smul_eq_mul]

/-- The transition kernel at date `n`: given the history up to `n`, draw
`X_{n+1}` from row `X_n` of `Q`. It ignores the history except for `X_n`
(the Markov property). -/
def stepKernel (Q : Matrix Z Z ℝ) (n : ℕ) : Kernel (Iic n → Z) Z where
  toFun r := toMeasure (Q (r ⟨n, Finset.mem_Iic.2 le_rfl⟩))
  measurable' := Measurable.of_discrete

omit [DecidableEq Z] in
theorem isMarkovKernel_stepKernel (hQ : IsStochastic Q) (n : ℕ) :
    IsMarkovKernel (stepKernel Q n) :=
  ⟨fun _ => isProbabilityMeasure_toMeasure ⟨fun w => hQ.1 _ w, hQ.2 _⟩⟩

/-- **The Markov chain on infinite paths** (Ionescu-Tulcea): the law of
`(X₀, X₁, …)` with `X₀ ∼ μ` and transitions `Q`. `μ` is meant to be a
distribution (negative entries would be clipped); every theorem assumes
`μ ∈ Distributions Z`. -/
def pathMeasure (hQ : IsStochastic Q) (μ : Z → ℝ) : Measure (ℕ → Z) :=
  haveI := isMarkovKernel_stepKernel hQ
  Kernel.trajMeasure (X := fun _ => Z) (toMeasure μ) (stepKernel Q)

/-- The first `n + 1` coordinates of a path. -/
def pre (n : ℕ) (ω : ℕ → Z) : Fin (n + 1) → Z := fun i => ω (i : ℕ)

omit [Fintype Z] [MeasurableSingletonClass Z] [DecidableEq Z] in
theorem measurable_pre (n : ℕ) : Measurable (pre (Z := Z) n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

omit [DecidableEq Z] in
/-- **The finite-dimensional laws are the Markov path probabilities**: the
expectation of any functional of `(X₀, …, Xₙ)` under `pathMeasure` is `Ex`. -/
theorem integral_pre (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) :
    ∀ (n : ℕ) (g : (Fin (n + 1) → Z) → ℝ),
      ∫ ω, g (pre n ω) ∂(pathMeasure hQ μ) = Ex Q μ n g := by
  have := isMarkovKernel_stepKernel hQ
  have := isProbabilityMeasure_toMeasure hμ
  intro n
  induction n with
  | zero =>
    intro g
    have hmap : (pathMeasure hQ μ).map (frestrictLe 0) =
        (toMeasure μ).map (MeasurableEquiv.piUnique (fun _ : Iic 0 => Z)).symm := by
      rw [pathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    set G0 : (Π _ : Iic 0, Z) → ℝ :=
      fun r => g (fun i => r ⟨(i : ℕ), Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩)
    have e : (∫ ω, g (pre 0 ω) ∂(pathMeasure hQ μ)) =
        ∫ r, G0 r ∂((pathMeasure hQ μ).map (frestrictLe 0)) := by
      rw [integral_map (measurable_frestrictLe 0).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      rfl
    rw [e, hmap, integral_map (by fun_prop) Measurable.of_discrete.aestronglyMeasurable,
      integral_toMeasure hμ.1]
    unfold Ex
    rw [← (Equiv.funUnique (Fin 1) Z).symm.sum_comp]
    rfl
  | succ n ih =>
    intro g
    set G : (Π _ : Iic n, Z) × Z → ℝ := fun p =>
      g (Fin.snoc (α := fun _ => Z)
        (fun i : Fin (n + 1) => p.1 ⟨(i : ℕ), Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) p.2)
    have e : ∀ ω, g (pre (n + 1) ω) = G (frestrictLe n ω, ω (n + 1)) := by
      intro ω
      simp only [G]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [pre]
      · simp [pre, frestrictLe]
    simp_rw [e]
    rw [← integral_map (φ := fun ω => (frestrictLe n ω, ω (n + 1))) (by fun_prop)
      Measurable.of_discrete.aestronglyMeasurable]
    rw [pathMeasure, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.integral_compProd Integrable.of_finite, ← pathMeasure]
    have hin : ∀ r : Π _ : Iic n, Z, ∫ w, G (r, w) ∂(stepKernel Q n r) =
        ∑ w, Q (r ⟨n, Finset.mem_Iic.2 le_rfl⟩) w * G (r, w) := fun r =>
      integral_toMeasure (fun w => hQ.1 _ w) _
    simp_rw [hin]
    rw [integral_map (by fun_prop) Measurable.of_discrete.aestronglyMeasurable]
    rw [ex_succ]
    rw [← ih]
    rfl

omit [DecidableEq Z] in
/-- **Probabilities of events about `(X₀, …, Xₙ)`.** -/
theorem measureReal_pre (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) (n : ℕ)
    (p : (Fin (n + 1) → Z) → Prop) [DecidablePred p] :
    (pathMeasure hQ μ).real {ω | p (pre n ω)} = Ex Q μ n (fun x => if p x then 1 else 0) := by
  have hm : MeasurableSet {ω : ℕ → Z | p (pre n ω)} :=
    measurable_pre n (MeasurableSet.of_discrete (s := {x | p x}))
  rw [← integral_indicator_one hm, ← integral_pre hQ hμ n]
  congr 1
  funext ω
  by_cases h : p (pre n ω) <;> simp [h]

/-- **`pathMeasure` is the Markov chain**: its finite-dimensional distributions are
`P(X₀ = x₀, …, Xₙ = xₙ) = μ(x₀) Q(x₀, x₁) ⋯ Q(xₙ₋₁, xₙ)`. -/
theorem pathMeasure_cylinder (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) (n : ℕ)
    (x : Fin (n + 1) → Z) :
    (pathMeasure hQ μ).real {ω | ∀ i : Fin (n + 1), ω i = x i} = pathProb Q μ n x := by
  have : {ω : ℕ → Z | ∀ i : Fin (n + 1), ω i = x i} = {ω | pre n ω = x} := by
    ext ω; simp [pre, funext_iff]
  rw [this, measureReal_pre hQ hμ n (fun y => y = x)]
  unfold Ex
  simp

omit [DecidableEq Z] in
/-- `pathMeasure` is a probability measure when `μ` is a distribution. -/
theorem isProbabilityMeasure_pathMeasure (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) :
    IsProbabilityMeasure (pathMeasure hQ μ) := by
  have := isMarkovKernel_stepKernel hQ
  have := isProbabilityMeasure_toMeasure hμ
  unfold pathMeasure
  infer_instance

/-! ### The strong law -/

/-- **The strong law of large numbers for finite Markov chains.** For an
irreducible stochastic `Q` with invariant `π`, any `f`, and any initial
distribution `μ`, almost every infinite path of the chain has time averages
`(1/(n+1)) Σ_{t ≤ n} f(X_t)` converging to `π · f`. -/
theorem strong_law (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) (hμ : μ ∈ Distributions Z) :
    ∀ᵐ ω ∂(pathMeasure hQ μ), Tendsto (fun n => timeAvg f n (pre n ω)) atTop (𝓝 (π ⬝ᵥ f)) := by
  have := isProbabilityMeasure_pathMeasure hQ hμ
  set P := pathMeasure hQ μ
  obtain ⟨C, hC⟩ := tail_four hQ hirr hπ f
  set A : ℕ → ℕ → Set (ℕ → Z) := fun k n =>
    {ω | 1 / ((k : ℝ) + 1) ≤ |timeAvg f n (pre n ω) - π ⬝ᵥ f|}
  have hC0 : 0 ≤ C := by
    have h := hC μ hμ 0 1 one_pos
    have h0 : 0 ≤ Ex Q μ 0 (fun x => if 1 ≤ |timeAvg f 0 x - π ⬝ᵥ f| then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (pathProb_nonneg hQ hμ 0 x) (by dsimp only; split_ifs <;> norm_num)
    have := h0.trans h
    simpa using this
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hev : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A k n := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set D := C / δ ^ 4
    have hbd : ∀ n, P (A k n) ≤ ENNReal.ofReal (D * (1 / ((n : ℝ) + 1) ^ 2)) := by
      intro n
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      have := measureReal_pre hQ hμ n (fun x => δ ≤ |timeAvg f n x - π ⬝ᵥ f|)
      simp only [A]
      rw [this]
      refine (hC μ hμ n δ hδ).trans (le_of_eq ?_)
      simp only [D]
      field_simp
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left D)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 hev] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [A, Set.mem_ofPred_eq, not_le] at this
  rw [Real.dist_eq]
  exact this.trans hk

/-- **Each worker's long-run unemployment rate.** With separation probability
`s` and job-finding probability `φ` in `(0, 1]` (state `1` is unemployment),
almost every employment history of a single worker spends a long-run fraction
`s/(s + φ)` of periods unemployed, from any initial distribution: the
individual time average equals the cross-sectional unemployment rate. -/
theorem employment_strong_law {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ) (hf1 : φ ≤ 1)
    {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    ∀ᵐ ω ∂(pathMeasure (employment_isStochastic hs.le hs1 hf.le hf1) μ),
      Tendsto (fun n => timeAvg (fun z => if z = 1 then 1 else 0) n (pre n ω)) atTop
        (𝓝 (s / (s + φ))) := by
  have hπ := (employment_stationary hs hs1 hf hf1).1
  have hval : employmentDist s φ ⬝ᵥ (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) =
      s / (s + φ) := by
    simp [employmentDist, dotProduct]
  have := strong_law (employment_isStochastic hs.le hs1 hf.le hf1)
    (employment_isIrreducible hs hf) hπ (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) hμ
  rwa [hval] at this

end PathMeasure

end MarkovSLLN
end Econ
