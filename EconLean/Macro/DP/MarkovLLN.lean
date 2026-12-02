/-
# The ergodic theorem along sample paths: a law of large numbers for Markov chains

Cf. Norris (1997), *Markov Chains*, Thm 1.10.2 (the strong law); Levin–Peres–Wilmer, *Markov Chains
and Mixing Times*, §4.7 and Thm C.1; Meyn–Tweedie, ch. 17 (the Poisson
equation and martingale method); Stokey–Lucas ch. 11; Ljungqvist–Sargent ch. 2.

**The economics.** In a heterogeneous-agent model a single household's
idiosyncratic state follows a finite Markov chain `Q`. `Macro/DP/Irreducible.lean`
shows the *expected* fraction of time spent in each state converges to the
stationary distribution `π`. The economically relevant statement is about one
household's **realized** history: the fraction of its own life spent
unemployed, or its own average income, is close to the stationary value with
probability tending to one. This (in the weak-law sense proved here; the
almost-sure version is the strong law) is what licenses reading the stationary
distribution as a long-run time average for each individual, not just as a
cross-section.

**Setting.** The law of the first `n + 1` states `X₀, …, Xₙ` of the chain
started from `μ` is the path measure `pathProb` on `Fin (n + 1) → Z`:
`P(x) = μ(x₀) ∏ Q(x_{i}, x_{i+1})`. `Ex μ Q n F` is the expectation of a path
functional `F` under it.
* `pathProb_nonneg`, `ex_one`, `ex_last_marginal`: `P` is a probability on
  paths, and the law of `Xₙ` is `μ Qⁿ`.

**Results.** Let `Q` be stochastic and irreducible with invariant `π`, and
let `f : Z → ℝ`.
* `harmonic_const`: `Q u = u` forces `u` constant (maximum principle).
* `poisson_exists`, `poisson_unique`: the **Poisson equation** `u − Q u = g`
  has a solution whenever `π · g = 0`, unique up to an additive constant.
* `lln_L2`, **the law of large numbers in mean square with a rate**: there is
  `C`, independent of the initial distribution `μ` and of `n`, with
  `E_μ[((1/(n+1)) Σ_{t ≤ n} f(X_t) − π · f)²] ≤ C/(n + 1)`.
* `lln_prob_uniform`, `lln_prob`, **the weak law of large numbers**: for every
  `δ > 0`, `P_μ(|(1/(n+1)) Σ_{t ≤ n} f(X_t) − π · f| ≥ δ) ≤ C/(δ²(n + 1))`
  uniformly in the initial distribution, so it tends to `0`.
* `employment_lln`: a single worker's realized fraction of periods unemployed
  converges **in probability** to `s/(s + φ)` (`φ` the job-finding rate).
* `flip_lln`: the **periodic** flip chain, whose distribution need not converge
  (it oscillates from any `μ ≠ (1/2, 1/2)`, `flip_not_tendsto`), still obeys the law. (Here it holds trivially: on
  every path the time average is within `1/(2(n+1))` of `1/2`.)

**Method.** Write `f − π·f = u − Q u` (Poisson). Then
`Σ_{t ≤ n} (f(X_t) − π·f) = u(X₀) − Qu(Xₙ) + Mₙ`, where
`Mₙ = Σ_{t=1}^n (u(X_t) − Qu(X_{t−1}))` has orthogonal increments, so
`E Mₙ² ≤ 4‖u‖²∞ n`.

**Deviations.** Convergence in mean square and in probability (the weak
law) here; the almost-sure version (Norris Thm 1.10.2) is
`MarkovSLLN.strong_law` in `MarkovStrongLaw.lean`. Finite state
space. The path measure here is built on finite horizons; for each `n` it is
the exact law of `(X₀, …, Xₙ)` (the infinite-path measure is
`MarkovSLLN.pathMeasure`).
-/
module

public import EconLean.Macro.DP.Irreducible
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace MarkovLLN

open Filter Topology Finset Matrix

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### The path measure -/

/-- The probability of the path `x₀, …, xₙ` for the chain `Q` started from `μ`. -/
def pathProb (Q : Matrix Z Z ℝ) (μ : Z → ℝ) : (n : ℕ) → (Fin (n + 1) → Z) → ℝ
  | 0, x => μ (x 0)
  | n + 1, x => pathProb Q μ n (Fin.init x) * Q (x (Fin.last n).castSucc) (x (Fin.last (n + 1)))

/-- Expectation of a path functional. -/
def Ex (Q : Matrix Z Z ℝ) (μ : Z → ℝ) (n : ℕ) (F : (Fin (n + 1) → Z) → ℝ) : ℝ :=
  ∑ x, pathProb Q μ n x * F x

variable {Q : Matrix Z Z ℝ} {μ : Z → ℝ}

omit [DecidableEq Z] in
theorem pathProb_nonneg (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) :
    ∀ n x, 0 ≤ pathProb Q μ n x
  | 0, _ => hμ.1 _
  | n + 1, _ => mul_nonneg (pathProb_nonneg hQ hμ n _) (hQ.1 _ _)

omit [Fintype Z] [DecidableEq Z] in
theorem sum_snoc {M : Type*} [AddCommMonoid M] [Fintype Z] (n : ℕ)
    (F : (Fin (n + 2) → Z) → M) :
    ∑ x, F x = ∑ y : Fin (n + 1) → Z, ∑ z, F (Fin.snoc y z) := by
  rw [← (Fin.snocEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [DecidableEq Z] in
/-- **One-step conditioning**: integrating out the last state. -/
theorem ex_last (n : ℕ) (F : (Fin (n + 1) → Z) → ℝ) (G : Z → ℝ) :
    Ex Q μ (n + 1) (fun x => F (Fin.init x) * G (x (Fin.last (n + 1)))) =
      Ex Q μ n (fun y => F y * (Q *ᵥ G) (y (Fin.last n))) := by
  unfold Ex
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [pathProb, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

omit [DecidableEq Z] in
theorem mulVec_one_of_stochastic (hQ : IsStochastic Q) : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext z; simp [mulVec, dotProduct, hQ.2 z]

omit [DecidableEq Z] in
theorem ex_init (hQ : IsStochastic Q) (n : ℕ) (F : (Fin (n + 1) → Z) → ℝ) :
    Ex Q μ (n + 1) (fun x => F (Fin.init x)) = Ex Q μ n F := by
  have := ex_last (Q := Q) (μ := μ) n F (fun _ => 1)
  simp only [mul_one, mulVec_one_of_stochastic hQ] at this
  exact this

omit [DecidableEq Z] in
theorem ex_one (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) :
    ∀ n, Ex Q μ n (fun _ => 1) = 1
  | 0 => by
    unfold Ex
    simp only [pathProb, mul_one]
    rw [(Equiv.funUnique (Fin 1) Z).symm.sum_comp (fun x => μ (x 0)) |>.symm]
    simpa using hμ.2
  | n + 1 => by rw [ex_init hQ n (fun _ => 1), ex_one hQ hμ n]

omit [DecidableEq Z] in
theorem ex_mono (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) {n : ℕ}
    {F G : (Fin (n + 1) → Z) → ℝ} (h : ∀ x, F x ≤ G x) : Ex Q μ n F ≤ Ex Q μ n G :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pathProb_nonneg hQ hμ n x)

omit [DecidableEq Z] in
theorem ex_const (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) (n : ℕ) (c : ℝ) :
    Ex Q μ n (fun _ => c) = c := by
  have := ex_one hQ hμ n
  unfold Ex at this ⊢
  rw [← Finset.sum_mul, mul_one] at this
  rw [← Finset.sum_mul, this, one_mul]

omit [DecidableEq Z] in
theorem ex_add {n : ℕ} (F G : (Fin (n + 1) → Z) → ℝ) :
    Ex Q μ n (fun x => F x + G x) = Ex Q μ n F + Ex Q μ n G := by
  unfold Ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq Z] in
theorem ex_smul {n : ℕ} (c : ℝ) (F : (Fin (n + 1) → Z) → ℝ) :
    Ex Q μ n (fun x => c * F x) = c * Ex Q μ n F := by
  unfold Ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

/-- **The law of `Xₙ` is `μ Qⁿ`.** -/
theorem ex_last_marginal (f : Z → ℝ) :
    ∀ n, Ex Q μ n (fun x => f (x (Fin.last n))) = (μ ᵥ* (Q ^ n)) ⬝ᵥ f
  | 0 => by
    unfold Ex
    simp only [pathProb, pow_zero, vecMul_one, dotProduct]
    rw [(Equiv.funUnique (Fin 1) Z).symm.sum_comp (fun x => μ (x 0) * f (x (Fin.last 0))) |>.symm]
    rfl
  | n + 1 => by
    have := ex_last (Q := Q) (μ := μ) n (fun _ => 1) f
    simp only [one_mul] at this
    rw [this, ex_last_marginal (Q *ᵥ f) n, dotProduct_mulVec, vecMul_vecMul, ← pow_succ]

/-! ### Harmonic functions and the Poisson equation -/

/-- **Maximum principle**: a harmonic function of an irreducible chain is
constant. -/
theorem harmonic_const (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {u : Z → ℝ}
    (hu : Q *ᵥ u = u) (z z' : Z) : u z = u z' := by
  have hpow : ∀ n, (Q ^ n) *ᵥ u = u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hu, ih]
  -- compare both to a maximizer
  have : Nonempty Z := ⟨z⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have key : ∀ w, u w = u m := by
    intro w
    obtain ⟨n, hn⟩ := hirr m w
    have hs := (hQ.pow n)
    have h1 : ∑ v, (Q ^ n) m v * (u m - u v) = 0 := by
      have e := congrFun (hpow n) m
      simp only [mulVec, dotProduct] at e
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2 m, one_mul, e, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      mul_nonneg (hs.1 m v) (sub_nonneg.2 (hm v (Finset.mem_univ v)))).1 h1 w (Finset.mem_univ w)
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hn.ne'
    · linarith
  rw [key z, key z']

/-- **The Poisson equation** `u − Q u = g` is solvable when `π · g = 0`. -/
theorem poisson_exists (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) {g : Z → ℝ} (hg : π ⬝ᵥ g = 0) : ∃ u, u - Q *ᵥ u = g := by
  set T : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) := Matrix.mulVecLin (1 - Q) with hT
  have hTapp : ∀ u, T u = u - Q *ᵥ u := fun u => by
    simp [hT]
  set ψ : (Z → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => π ⬝ᵥ v
      map_add' := dotProduct_add π
      map_smul' := fun c v => by simp [dotProduct_smul] } with hψ
  have hψapp : ∀ v, ψ v = π ⬝ᵥ v := fun _ => rfl
  -- the kernel of `T` is contained in the constants
  have hker : LinearMap.ker T ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := by
    intro u hu
    rw [LinearMap.mem_ker, hTapp, sub_eq_zero] at hu
    obtain ⟨z₀⟩ : Nonempty Z := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hπ.1.2
      simp at this
    rw [Submodule.mem_span_singleton]
    exact ⟨u z₀, funext fun z => by simp [harmonic_const hQ hirr hu.symm z₀ z]⟩
  have hkerdim : Module.finrank ℝ (LinearMap.ker T) ≤ 1 :=
    (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
  -- the range of `T` lies in `π⊥`
  have hrange : LinearMap.range T ≤ LinearMap.ker ψ := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hψapp, hTapp, dotProduct_sub, dotProduct_mulVec, hπ.2, sub_self]
  have hπne : LinearMap.ker ψ ≠ ⊤ := by
    intro h
    have hππ : π ∈ LinearMap.ker ψ := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hψapp] at hππ
    have hz : π = 0 := by
      funext z
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_self_nonneg (π z))).1 hππ z
        (Finset.mem_univ z)
      exact mul_self_eq_zero.1 this
    have := hπ.1.2
    simp [hz] at this
  have hlt := Submodule.finrank_lt hπne
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have heq : LinearMap.range T = LinearMap.ker ψ :=
    Submodule.eq_of_le_of_finrank_le hrange (by
      simp only [Module.finrank_fintype_fun_eq_card] at hlt hrn
      omega)
  have hgψ : g ∈ LinearMap.ker ψ := by rw [LinearMap.mem_ker, hψapp, hg]
  rw [← heq] at hgψ
  obtain ⟨u, hu⟩ := hgψ
  exact ⟨u, by rw [← hTapp, hu]⟩

/-- The Poisson equation determines `u` up to an additive constant. -/
theorem poisson_unique (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {u v g : Z → ℝ}
    (hu : u - Q *ᵥ u = g) (hv : v - Q *ᵥ v = g) (z z' : Z) : u z - v z = u z' - v z' := by
  have h : Q *ᵥ (u - v) = u - v := by
    rw [mulVec_sub]
    funext w
    have a := congrFun hu w
    have b := congrFun hv w
    simp only [Pi.sub_apply] at a b ⊢
    linarith
  have := harmonic_const hQ hirr h z z'
  simpa using this

/-! ### The martingale decomposition -/

/-- The path sum `Σ_{t ≤ n} g(X_t)`. -/
def pathSum (g : Z → ℝ) (n : ℕ) (x : Fin (n + 1) → Z) : ℝ := ∑ i, g (x i)

/-- The martingale `Mₙ = Σ_{t=1}^n (u(X_t) − Qu(X_{t−1}))`. -/
def mart (Q : Matrix Z Z ℝ) (u : Z → ℝ) : (n : ℕ) → (Fin (n + 1) → Z) → ℝ
  | 0, _ => 0
  | n + 1, x => mart Q u n (Fin.init x) +
      (u (x (Fin.last (n + 1))) - (Q *ᵥ u) (x (Fin.last n).castSucc))

omit [Fintype Z] [DecidableEq Z] in
theorem pathSum_succ (g : Z → ℝ) (n : ℕ) (x : Fin (n + 2) → Z) :
    pathSum g (n + 1) x = pathSum g n (Fin.init x) + g (x (Fin.last (n + 1))) := by
  simp only [pathSum, Fin.sum_univ_castSucc]
  rfl

omit [DecidableEq Z] in
/-- **Martingale decomposition** of the path sum of `u − Qu`. -/
theorem pathSum_eq (u : Z → ℝ) :
    ∀ n x, pathSum (u - Q *ᵥ u) n x = u (x 0) - (Q *ᵥ u) (x (Fin.last n)) + mart Q u n x
  | 0, x => by simp [pathSum, mart]
  | n + 1, x => by
    rw [pathSum_succ, pathSum_eq u n (Fin.init x)]
    simp only [mart, Pi.sub_apply, Fin.init]
    rw [show (Fin.castSucc (0 : Fin (n + 1))) = 0 from rfl]
    ring

omit [DecidableEq Z] in
theorem abs_mulVec_le (hQ : IsStochastic Q) {u : Z → ℝ} {K : ℝ} (hK : ∀ z, |u z| ≤ K) (z : Z) :
    |(Q *ᵥ u) z| ≤ K := by
  simp only [mulVec, dotProduct]
  calc |∑ w, Q z w * u w| ≤ ∑ w, |Q z w * u w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, Q z w * K := Finset.sum_le_sum fun w _ => by
        rw [abs_mul, abs_of_nonneg (hQ.1 z w)]
        exact mul_le_mul_of_nonneg_left (hK w) (hQ.1 z w)
    _ = K := by rw [← Finset.sum_mul, hQ.2 z, one_mul]

omit [DecidableEq Z] in
/-- **Orthogonal increments**: `E Mₙ² ≤ 4K² n`. -/
theorem ex_mart_sq (hQ : IsStochastic Q) (hμ : μ ∈ Distributions Z) {u : Z → ℝ} {K : ℝ}
    (hK : ∀ z, |u z| ≤ K) : ∀ n, Ex Q μ n (fun x => mart Q u n x ^ 2) ≤ 4 * K ^ 2 * n
  | 0 => by simp [mart, Ex]
  | n + 1 => by
    have ih := ex_mart_sq hQ hμ hK n
    -- expand the square
    have hexp : (fun x : Fin (n + 2) → Z => mart Q u (n + 1) x ^ 2) = fun x =>
        mart Q u n (Fin.init x) ^ 2 +
          (2 * (mart Q u n (Fin.init x) * u (x (Fin.last (n + 1)))) -
            2 * (mart Q u n (Fin.init x) * (Q *ᵥ u) ((Fin.init x) (Fin.last n)))) +
          (u (x (Fin.last (n + 1))) - (Q *ᵥ u) (x (Fin.last n).castSucc)) ^ 2 := by
      funext x; simp only [mart, Fin.init]; ring
    rw [hexp, ex_add, ex_add]
    -- the cross term vanishes
    have hcross : Ex Q μ (n + 1) (fun x => 2 * (mart Q u n (Fin.init x) * u (x (Fin.last (n + 1)))) -
        2 * (mart Q u n (Fin.init x) * (Q *ᵥ u) ((Fin.init x) (Fin.last n)))) = 0 := by
      have e1 := ex_last (Q := Q) (μ := μ) n (fun y => mart Q u n y) u
      have e2 := ex_init (μ := μ) hQ n (fun y => mart Q u n y * (Q *ᵥ u) (y (Fin.last n)))
      have : (fun x : Fin (n + 2) → Z => 2 * (mart Q u n (Fin.init x) * u (x (Fin.last (n + 1)))) -
          2 * (mart Q u n (Fin.init x) * (Q *ᵥ u) ((Fin.init x) (Fin.last n)))) =
          fun x => 2 * (mart Q u n (Fin.init x) * u (x (Fin.last (n + 1)))) +
            (-2) * (mart Q u n (Fin.init x) * (Q *ᵥ u) ((Fin.init x) (Fin.last n))) := by
        funext x; ring
      rw [this, ex_add, ex_smul, ex_smul, e1, e2]
      ring
    have hsq : Ex Q μ (n + 1) (fun x =>
        (u (x (Fin.last (n + 1))) - (Q *ᵥ u) (x (Fin.last n).castSucc)) ^ 2) ≤ 4 * K ^ 2 := by
      rw [← ex_const hQ hμ (n + 1) (4 * K ^ 2)]
      refine ex_mono hQ hμ fun x => ?_
      have h1 := hK (x (Fin.last (n + 1)))
      have h2 := abs_mulVec_le hQ hK (x (Fin.last n).castSucc)
      have h3 : |u (x (Fin.last (n + 1))) - (Q *ᵥ u) (x (Fin.last n).castSucc)| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith)
      have : (u (x (Fin.last (n + 1))) - (Q *ᵥ u) (x (Fin.last n).castSucc)) ^ 2 ≤ (2 * K) ^ 2 :=
        sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      linarith
    rw [ex_init hQ n (fun y => mart Q u n y ^ 2), hcross]
    push_cast
    linarith

/-! ### The law of large numbers -/

/-- The **time average** `(1/(n+1)) Σ_{t ≤ n} f(X_t)` along a path. -/
def timeAvg (f : Z → ℝ) (n : ℕ) (x : Fin (n + 1) → Z) : ℝ := (1 / ((n : ℝ) + 1)) * pathSum f n x

/-- **The ergodic theorem in mean square, with a rate.** For an irreducible
stochastic `Q` with invariant `π` and any `f`, there is `C` such that from
**every** initial distribution `μ`,
`E_μ[(time average of f − π · f)²] ≤ C/(n + 1)`. -/
theorem lln_L2 (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ,
      Ex Q μ n (fun x => (timeAvg f n x - π ⬝ᵥ f) ^ 2) ≤ C / ((n : ℝ) + 1) := by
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
  refine ⟨12 * K ^ 2, fun μ hμ n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  -- rewrite the deviation through the martingale decomposition
  have hdev : ∀ x, timeAvg f n x - c =
      (1 / ((n : ℝ) + 1)) * (u (x 0) - (Q *ᵥ u) (x (Fin.last n)) + mart Q u n x) := by
    intro x
    rw [← pathSum_eq, hu]
    simp only [timeAvg, pathSum, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hbound : ∀ x, (timeAvg f n x - c) ^ 2 ≤
      (1 / ((n : ℝ) + 1)) ^ 2 * (3 * (2 * K ^ 2) + 3 * mart Q u n x ^ 2) := by
    intro x
    rw [hdev, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hK (x 0)
    have h2 := abs_mulVec_le hQ hK (x (Fin.last n))
    have a1 : u (x 0) ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have a2 : (Q *ᵥ u) (x (Fin.last n)) ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith [sq_nonneg (u (x 0) + (Q *ᵥ u) (x (Fin.last n))),
      sq_nonneg (u (x 0) - mart Q u n x), sq_nonneg ((Q *ᵥ u) (x (Fin.last n)) + mart Q u n x)]
  calc Ex Q μ n (fun x => (timeAvg f n x - c) ^ 2)
      ≤ Ex Q μ n (fun x => (1 / ((n : ℝ) + 1)) ^ 2 * (3 * (2 * K ^ 2) + 3 * mart Q u n x ^ 2)) :=
        ex_mono hQ hμ hbound
    _ = (1 / ((n : ℝ) + 1)) ^ 2 * (3 * (2 * K ^ 2) + 3 * Ex Q μ n (fun x => mart Q u n x ^ 2)) := by
        rw [ex_smul, ex_add, ex_const hQ hμ, ex_smul]
    _ ≤ (1 / ((n : ℝ) + 1)) ^ 2 * (3 * (2 * K ^ 2) + 3 * (4 * K ^ 2 * n)) := by
        have := ex_mart_sq hQ hμ hK n
        gcongr
    _ ≤ 12 * K ^ 2 / ((n : ℝ) + 1) := by
        rw [div_pow, one_pow, one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hn]
        have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
        nlinarith [mul_nonneg hK0 (Nat.cast_nonneg (α := ℝ) n)]

/-- **The weak law with a rate, uniform in the initial distribution.** -/
theorem lln_prob_uniform (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) :
    ∃ C, ∀ μ ∈ Distributions Z, ∀ n : ℕ, ∀ δ > 0,
      Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) ≤
        C / (δ ^ 2 * ((n : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := lln_L2 hQ hirr hπ f
  refine ⟨C, fun μ hμ n δ hδ => ?_⟩
  rw [show C / (δ ^ 2 * ((n : ℝ) + 1)) = C / ((n : ℝ) + 1) / δ ^ 2 by
    rw [div_div, mul_comm]]
  rw [le_div_iff₀ (by positivity)]
  calc Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) * δ ^ 2
      = Ex Q μ n (fun x => δ ^ 2 * if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) := by
        rw [ex_smul, mul_comm]
    _ ≤ Ex Q μ n (fun x => (timeAvg f n x - π ⬝ᵥ f) ^ 2) := by
        refine ex_mono hQ hμ fun x => ?_
        split_ifs with h
        · rw [mul_one, ← sq_abs (timeAvg f n x - π ⬝ᵥ f)]
          exact pow_le_pow_left₀ hδ.le h 2
        · rw [mul_zero]; exact sq_nonneg _
    _ ≤ C / ((n : ℝ) + 1) := hC μ hμ n

/-- **The weak law of large numbers for Markov chains.** For every `δ > 0`
and every initial distribution, the probability that the realized time
average of `f` differs from `π · f` by at least `δ` tends to zero. -/
theorem lln_prob (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) (hμ : μ ∈ Distributions Z) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := lln_prob_uniform hQ hirr hπ f
  have hcheb : ∀ n : ℕ, Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) ≤
      C / δ ^ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have := hC μ hμ n δ hδ
    rwa [show C / (δ ^ 2 * ((n : ℝ) + 1)) = C / δ ^ 2 * (1 / ((n : ℝ) + 1)) by
      field_simp] at this
  have hnn : ∀ n : ℕ, 0 ≤ Ex Q μ n (fun x => if δ ≤ |timeAvg f n x - π ⬝ᵥ f| then 1 else 0) :=
    fun n => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pathProb_nonneg hQ hμ n x) (by dsimp only; split_ifs <;> norm_num)
  have hlim : Tendsto (fun n : ℕ => C / δ ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C / δ ^ 2)
  exact squeeze_zero hnn hcheb hlim

/-! ### Applications -/

/-- **A worker's realized unemployment rate.** With separation probability `s`
and job-finding probability `φ` in `(0, 1]` (state `1` is unemployment), the
fraction of the first `n + 1` periods that a single worker spends unemployed
converges **in probability** to `s/(s + φ)`, from any initial distribution.
(The edge case `s = 0 < φ`, not irreducible, has limit `0` and is excluded.) -/
theorem employment_lln {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ) (hf1 : φ ≤ 1)
    {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Ex (employment s φ) μ n
      (fun x => if δ ≤ |timeAvg (fun z => if z = 1 then 1 else 0) n x - s / (s + φ)| then 1 else 0))
      atTop (𝓝 0) := by
  have hQ := employment_isStochastic hs.le hs1 hf.le hf1
  have hπ := (employment_stationary hs hs1 hf hf1).1
  have hval : employmentDist s φ ⬝ᵥ (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) =
      s / (s + φ) := by
    simp [employmentDist, dotProduct]
  have := lln_prob hQ (employment_isIrreducible hs hf) hπ
    (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) hμ hδ
  rwa [hval] at this

/-- **Periodic chains obey the law of large numbers**: for the flip chain the
realized fraction of time in state `0` converges in probability to `1/2`, from
any initial distribution, although the distribution itself need not converge
(`flip_not_tendsto`). Here it holds trivially: on every path the time average
is within `1/(2(n+1))` of `1/2`. -/
theorem flip_lln {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Ex flipChain μ n
      (fun x => if δ ≤ |timeAvg (fun z => if z = 0 then 1 else 0) n x - 1 / 2| then 1 else 0))
      atTop (𝓝 0) := by
  have hval : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ (fun z : Fin 2 => if z = 0 then (1 : ℝ) else 0) =
      1 / 2 := by
    simp [dotProduct]
  have := lln_prob flip_isStochastic flip_isIrreducible flip_invariant.1
    (fun z : Fin 2 => if z = 0 then (1 : ℝ) else 0) hμ hδ
  rwa [hval] at this

end MarkovLLN
end Econ
