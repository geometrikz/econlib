/-
# The asymptotic variance of Markov time averages (the variance in the Markov CLT)

Meyn–Tweedie, *Markov Chains and Stochastic Stability*, ch. 17 (Thm 17.0.1 and
the Poisson-equation representation of the asymptotic variance); Kemeny–Snell
(1960), *Finite Markov Chains*, §4.6; cf. Norris (1997) for the strong law.

**The economics.** `Macro/DP/MarkovLLN.lean` shows that a household's realized
time average of an idiosyncratic quantity (its unemployment rate, its average
income) concentrates around the stationary mean. How dispersed are realized
averages across households after `n` periods? To first order their mean
squared deviation from `π·f` is `σ²/(n+1)`, where `σ²` is the **asymptotic
(long-run) variance**. It depends on
persistence, not only on the stationary distribution: persistent shocks make
lifetime averages more unequal. `σ²` is also the variance in the Markov-chain
central limit theorem.

**Results.** Let `Q` be stochastic and irreducible with invariant `π`, `f`
any function, and `u` any solution of the Poisson equation
`u − Qu = f − π·f` (it exists by `MarkovLLN.poisson_exists`).
* `condVar_eq_sum`, `condVar_nonneg`: the conditional variance
  `h = Q(u²) − (Qu)²` is pointwise nonnegative.
* `ex_mart_sq_eq`: the martingale `Mₙ` of the Poisson decomposition has
  `E Mₙ² = Σ_{k<n} (μQᵏ)·h` exactly (orthogonal increments).
* `asymVar_tendsto`, **the asymptotic variance**: from every initial
  distribution `μ`,
  `(1/(n+1)) E_μ[(Σ_{t ≤ n} f(X_t) − (n+1) π·f)²] → σ² := π·h`.
* `asymVar_eq`: `σ² = π·(u² − (Qu)²)`, and `asymVar_nonneg`: `σ² ≥ 0`.
* `asymVar_indep`: any two Poisson solutions give the same `σ²`.
* `iid_asymVar`: when `X₁, X₂, …` are i.i.d. draws from `π` (after an
  arbitrary `X₀ ∼ μ`; full support of `π` is assumed for convenience), `σ²` is
  the ordinary variance `π·f² − (π·f)²`.
* `employment_asymVar`: for the unemployment indicator of the two-state
  worker chain (separation `s`, job finding `φ`), with persistence
  `λ = 1 − s − φ`, `σ² = u*(1 − u*)(1 + λ)/(1 − λ)`, `u* = s/(s + φ)`: the
  i.i.d. variance `u*(1 − u*)` scaled by the factor `(1 + λ)/(1 − λ)`, which
  is increasing in persistence `λ` (the monotonicity is not stated as a
  separate lemma).
* `flip_asymVar`: the periodic flip chain has `σ² = 0` (its time averages are
  deterministic up to `O(1/n)` path by path, cf. `MarkovLLN.flip_lln`).

**Deviations.** This is the variance in the CLT, not the CLT itself:
convergence in distribution of `√n` times the centred average to `N(0, σ²)`
is not formalized. The almost-sure strong law is also not formalized (it needs
a measure on infinite paths). Finite state space; `σ²` is defined through a
Poisson solution `u` supplied as a hypothesis (any solution gives the same
value, `asymVar_indep`).
-/
module

public import EconLean.Macro.DP.MarkovLLN
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace Econ
namespace MarkovVar

open Filter Topology Finset Matrix Econ.MarkovLLN

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ} {μ : Z → ℝ}

/-- The **conditional variance** of `u(X_{t+1})` given `X_t = z`. -/
def condVar (Q : Matrix Z Z ℝ) (u : Z → ℝ) (z : Z) : ℝ :=
  (Q *ᵥ fun w => u w ^ 2) z - (Q *ᵥ u) z ^ 2

omit [DecidableEq Z] in
theorem condVar_eq_sum (hQ : IsStochastic Q) (u : Z → ℝ) (z : Z) :
    condVar Q u z = ∑ w, Q z w * (u w - (Q *ᵥ u) z) ^ 2 := by
  have h1 : ∑ w, Q z w = 1 := hQ.2 z
  simp only [condVar, mulVec, dotProduct]
  have : ∀ m : ℝ, ∑ w, Q z w * (u w - m) ^ 2 =
      ∑ w, Q z w * u w ^ 2 - 2 * m * ∑ w, Q z w * u w + m ^ 2 * ∑ w, Q z w := by
    intro m
    have e : ∀ w, Q z w * (u w - m) ^ 2 =
        Q z w * u w ^ 2 - 2 * m * (Q z w * u w) + m ^ 2 * Q z w := fun w => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [this, h1]
  ring

omit [DecidableEq Z] in
theorem condVar_nonneg (hQ : IsStochastic Q) (u : Z → ℝ) (z : Z) : 0 ≤ condVar Q u z := by
  rw [condVar_eq_sum hQ]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hQ.1 z w) (sq_nonneg _)

omit [DecidableEq Z] in
/-- **Orthogonal increments, exactly**: one more step adds the conditional
variance at the current state. -/
theorem ex_mart_sq_succ (hQ : IsStochastic Q) (u : Z → ℝ) (n : ℕ) :
    Ex Q μ (n + 1) (fun x => mart Q u (n + 1) x ^ 2) =
      Ex Q μ n (fun y => mart Q u n y ^ 2) + Ex Q μ n (fun y => condVar Q u (y (Fin.last n))) := by
  have hexp : (fun x : Fin (n + 2) → Z => mart Q u (n + 1) x ^ 2) = fun x =>
      ((mart Q u n (Fin.init x) - (Q *ᵥ u) ((Fin.init x) (Fin.last n))) ^ 2 +
        (2 * (mart Q u n (Fin.init x) - (Q *ᵥ u) ((Fin.init x) (Fin.last n)))) *
          u (x (Fin.last (n + 1)))) +
        1 * (fun w => u w ^ 2) (x (Fin.last (n + 1))) := by
    funext x; simp only [mart, Fin.init]; ring
  rw [hexp, ex_add, ex_add]
  rw [ex_init (μ := μ) hQ n (fun y => (mart Q u n y - (Q *ᵥ u) (y (Fin.last n))) ^ 2)]
  rw [ex_last (μ := μ) n (fun y => 2 * (mart Q u n y - (Q *ᵥ u) (y (Fin.last n)))) u]
  rw [ex_last (μ := μ) n (fun _ => (1 : ℝ)) (fun w => u w ^ 2)]
  rw [← ex_add, ← ex_add, ← ex_add]
  congr 1
  funext y
  simp only [condVar]
  ring

omit [DecidableEq Z] in
theorem ex_mart_sq_eq_sum (hQ : IsStochastic Q) (u : Z → ℝ) :
    ∀ n, Ex Q μ n (fun x => mart Q u n x ^ 2) =
      ∑ k ∈ range n, Ex Q μ k (fun y => condVar Q u (y (Fin.last k)))
  | 0 => by simp [mart, Ex]
  | n + 1 => by rw [ex_mart_sq_succ hQ, ex_mart_sq_eq_sum hQ u n, Finset.sum_range_succ]

/-- **`E Mₙ² = Σ_{k<n} (μQᵏ)·h`.** -/
theorem ex_mart_sq_eq (hQ : IsStochastic Q) (u : Z → ℝ) (n : ℕ) :
    Ex Q μ n (fun x => mart Q u n x ^ 2) = ∑ k ∈ range n, (μ ᵥ* (Q ^ k)) ⬝ᵥ condVar Q u := by
  rw [ex_mart_sq_eq_sum hQ]
  exact Finset.sum_congr rfl fun k _ => ex_last_marginal (condVar Q u) k

theorem sum_eq_cesaro (h : Z → ℝ) (m : ℕ) :
    ∑ k ∈ range (m + 1), (μ ᵥ* (Q ^ k)) ⬝ᵥ h = ((m : ℝ) + 1) * (cesaroAvg Q μ m ⬝ᵥ h) := by
  simp only [cesaroAvg, smul_dotProduct, sum_dotProduct, smul_eq_mul]
  field_simp

/-- `E Mₙ² / (n+1) → π·h`. -/
theorem mart_sq_tendsto [Nonempty Z] (hQ : IsStochastic Q) (hirr : IsIrreducible Q)
    {π : Z → ℝ} (hπ : IsInvariant Q π) (hμ : μ ∈ Distributions Z) (u : Z → ℝ) :
    Tendsto (fun n : ℕ => Ex Q μ n (fun x => mart Q u n x ^ 2) / ((n : ℝ) + 1)) atTop
      (𝓝 (π ⬝ᵥ condVar Q u)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hc := hirr.tendsto_cesaro hQ hπ hμ
  have hdot : Tendsto (fun m => cesaroAvg Q μ m ⬝ᵥ condVar Q u) atTop
      (𝓝 (π ⬝ᵥ condVar Q u)) := by
    have hcont : Continuous fun v : Z → ℝ => v ⬝ᵥ condVar Q u := by
      simp only [dotProduct]; fun_prop
    exact (hcont.tendsto π).comp hc
  have hratio : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1 + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h0.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    rw [sub_zero] at h1
    refine h1.congr fun m => ?_
    field_simp
    ring
  have := hratio.mul hdot
  rw [one_mul] at this
  refine this.congr fun m => ?_
  rw [ex_mart_sq_eq hQ, sum_eq_cesaro]
  push_cast
  field_simp

/-- The **asymptotic variance** `σ² = π · (Q(u²) − (Qu)²)`, where `u` is meant
to solve the Poisson equation `u − Qu = f − π·f` (it is `σ²` of `f` only for
such `u`; see `asymVar_tendsto`, `asymVar_indep`). -/
def asymVar (Q : Matrix Z Z ℝ) (π u : Z → ℝ) : ℝ := π ⬝ᵥ condVar Q u

omit [DecidableEq Z] in
theorem asymVar_eq {π : Z → ℝ} (hπ : IsInvariant Q π) (u : Z → ℝ) :
    asymVar Q π u = π ⬝ᵥ ((fun w => u w ^ 2) - (Q *ᵥ u) * (Q *ᵥ u)) := by
  have e : π ⬝ᵥ (Q *ᵥ fun w => u w ^ 2) = π ⬝ᵥ fun w => u w ^ 2 := by
    rw [dotProduct_mulVec, hπ.2]
  have : π ⬝ᵥ condVar Q u =
      π ⬝ᵥ (Q *ᵥ fun w => u w ^ 2) - π ⬝ᵥ ((Q *ᵥ u) * (Q *ᵥ u)) := by
    rw [← dotProduct_sub]; congr 1; funext z; simp [condVar, sq]
  rw [asymVar, this, e, dotProduct_sub]

omit [DecidableEq Z] in
theorem asymVar_nonneg (hQ : IsStochastic Q) {π : Z → ℝ} (hπ : IsInvariant Q π) (u : Z → ℝ) :
    0 ≤ asymVar Q π u :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hπ.1.1 z) (condVar_nonneg hQ u z)

/-- **The asymptotic variance of Markov time averages.** -/
theorem asymVar_tendsto (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (hμ : μ ∈ Distributions Z) (f : Z → ℝ) {u : Z → ℝ}
    (hu : u - Q *ᵥ u = f - fun _ => π ⬝ᵥ f) :
    Tendsto (fun n : ℕ =>
        Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * (π ⬝ᵥ f)) ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 (asymVar Q π u)) := by
  have : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hπ.1.2
    simp at this
  set c := π ⬝ᵥ f
  set K := ∑ z, |u z|
  have hK : ∀ z, |u z| ≤ K := fun z =>
    Finset.single_le_sum (f := fun z => |u z|) (fun z _ => abs_nonneg _) (Finset.mem_univ z)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun z _ => abs_nonneg _
  -- the centred sum is the boundary term plus the martingale
  have hdec : ∀ n x, pathSum f n x - ((n : ℝ) + 1) * c =
      (u (x 0) - (Q *ᵥ u) (x (Fin.last n))) + mart Q u n x := by
    intro n x
    rw [← pathSum_eq, hu]
    simp only [pathSum, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- error bound
  set b : ℕ → ℝ := fun n => 8 * K ^ 2 / Real.sqrt ((n : ℝ) + 1) + 4 * K ^ 2 / ((n : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at this
    have h3 := (h2.const_mul (8 * K ^ 2)).add (h1.const_mul (4 * K ^ 2))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun n => ?_
    simp only [b, Real.sqrt_div' 1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.sqrt_one]
    ring
  have hmain := mart_sq_tendsto hQ hirr hπ hμ u
  have herr : Tendsto (fun n : ℕ =>
      Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2) / ((n : ℝ) + 1) -
        Ex Q μ n (fun x => mart Q u n x ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := b) (fun n => ?_) hb
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set s := Real.sqrt ((n : ℝ) + 1)
    have hs : 0 < s := Real.sqrt_pos.2 hn
    have hss : s * s = (n : ℝ) + 1 := Real.mul_self_sqrt hn.le
    have hpt : ∀ x : Fin (n + 1) → Z,
        |(pathSum f n x - ((n : ℝ) + 1) * c) ^ 2 - mart Q u n x ^ 2| ≤
          (1 / s) * mart Q u n x ^ 2 + (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2) := by
      intro x
      rw [hdec]
      set B := u (x 0) - (Q *ᵥ u) (x (Fin.last n))
      set M := mart Q u n x
      have hB : |B| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [hK (x 0), abs_mulVec_le hQ hK (x (Fin.last n))])
      have hB2 : B ^ 2 ≤ 4 * K ^ 2 := by
        have := sq_le_sq' (abs_le.1 hB).1 (abs_le.1 hB).2; nlinarith
      have hcross : |2 * B * M| ≤ (1 / s) * M ^ 2 + s * B ^ 2 := by
        have k1 : (1 / s) * M ^ 2 + s * B ^ 2 - 2 * B * M = (M - s * B) ^ 2 / s := by
          field_simp; ring
        have k2 : (1 / s) * M ^ 2 + s * B ^ 2 + 2 * B * M = (M + s * B) ^ 2 / s := by
          field_simp; ring
        have p1 := div_nonneg (sq_nonneg (M - s * B)) hs.le
        have p2 := div_nonneg (sq_nonneg (M + s * B)) hs.le
        rw [abs_le]; constructor <;> linarith
      have hsB : s * B ^ 2 ≤ ((n : ℝ) + 1) * (4 * K ^ 2) / s := by
        rw [le_div_iff₀ hs, ← hss]
        nlinarith [mul_le_mul_of_nonneg_left hB2 (mul_nonneg hs.le hs.le)]
      calc |(B + M) ^ 2 - M ^ 2| = |2 * B * M + B ^ 2| := by congr 1; ring
        _ ≤ |2 * B * M| + |B ^ 2| := abs_add_le _ _
        _ ≤ (1 / s) * M ^ 2 + s * B ^ 2 + 4 * K ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg B)]; linarith
        _ ≤ _ := by linarith
    have hEM := ex_mart_sq hQ hμ hK n
    have hup : Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2) -
        Ex Q μ n (fun x => mart Q u n x ^ 2) ≤
        (1 / s) * Ex Q μ n (fun x => mart Q u n x ^ 2) +
          (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2) := by
      rw [← ex_smul, ← ex_const hQ hμ n (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2), ← ex_add]
      have e : Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2) -
          Ex Q μ n (fun x => mart Q u n x ^ 2) =
          Ex Q μ n (fun x =>
            (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2 + (-1) * mart Q u n x ^ 2) := by
        rw [ex_add, ex_smul]; ring
      rw [e]
      exact ex_mono hQ hμ fun x => by have := (abs_le.1 (hpt x)).2; linarith
    have hlo : -((1 / s) * Ex Q μ n (fun x => mart Q u n x ^ 2) +
          (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2)) ≤
        Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2) -
          Ex Q μ n (fun x => mart Q u n x ^ 2) := by
      have e : Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2) -
          Ex Q μ n (fun x => mart Q u n x ^ 2) =
          Ex Q μ n (fun x =>
            (pathSum f n x - ((n : ℝ) + 1) * c) ^ 2 + (-1) * mart Q u n x ^ 2) := by
        rw [ex_add, ex_smul]; ring
      have e2 : -((1 / s) * Ex Q μ n (fun x => mart Q u n x ^ 2) +
          (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2)) =
          Ex Q μ n (fun x => (-1) * ((1 / s) * mart Q u n x ^ 2 +
            (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2))) := by
        rw [ex_smul, ex_add, ex_smul, ex_const hQ hμ]; ring
      rw [e, e2]
      exact ex_mono hQ hμ fun x => by have := (abs_le.1 (hpt x)).1; linarith
    have hEM' : Ex Q μ n (fun x => mart Q u n x ^ 2) ≤ ((n : ℝ) + 1) * (4 * K ^ 2) := by
      nlinarith [sq_nonneg K]
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have habs := abs_le.2 ⟨hlo, hup⟩
    calc _ ≤ (1 / s) * Ex Q μ n (fun x => mart Q u n x ^ 2) +
          (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2) := habs
      _ ≤ (1 / s) * (((n : ℝ) + 1) * (4 * K ^ 2)) +
          (((n : ℝ) + 1) * (4 * K ^ 2) / s + 4 * K ^ 2) := by
          gcongr
      _ = b n * ((n : ℝ) + 1) := by
          simp only [b]
          field_simp
          ring
  have := hmain.add herr
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- The asymptotic variance does not depend on which Poisson solution is used. -/
theorem asymVar_indep (hQ : IsStochastic Q) (hirr : IsIrreducible Q) {π : Z → ℝ}
    (hπ : IsInvariant Q π) (f : Z → ℝ) {u v : Z → ℝ}
    (hu : u - Q *ᵥ u = f - fun _ => π ⬝ᵥ f) (hv : v - Q *ᵥ v = f - fun _ => π ⬝ᵥ f) :
    asymVar Q π u = asymVar Q π v :=
  tendsto_nhds_unique (asymVar_tendsto (μ := π) hQ hirr hπ hπ.1 f hu)
    (asymVar_tendsto (μ := π) hQ hirr hπ hπ.1 f hv)

/-! ### Examples -/

/-- **i.i.d. draws**: `σ²` is the ordinary variance of `f` under `π`. Here
`X₁, X₂, …` are i.i.d. `π` after an arbitrary `X₀ ∼ μ`; full support of `π` is
a convenience assumption (it gives irreducibility). -/
theorem iid_asymVar {π : Z → ℝ} (hπpos : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1)
    (hQ : ∀ z z', Q z z' = π z') (hμ : μ ∈ Distributions Z) (f : Z → ℝ) :
    Tendsto (fun n : ℕ =>
        Ex Q μ n (fun x => (pathSum f n x - ((n : ℝ) + 1) * (π ⬝ᵥ f)) ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 (π ⬝ᵥ (fun z => f z ^ 2) - (π ⬝ᵥ f) ^ 2)) := by
  have hsto : IsStochastic Q :=
    ⟨fun z z' => by rw [hQ]; exact (hπpos z').le, fun z => by simp only [hQ, hπ1]⟩
  have hirr : IsIrreducible Q := fun z z' => ⟨1, by rw [pow_one, hQ]; exact hπpos z'⟩
  have hinv : IsInvariant Q π := by
    refine ⟨⟨fun z => (hπpos z).le, hπ1⟩, ?_⟩
    funext z'
    simp only [vecMul, dotProduct, hQ, ← Finset.sum_mul, hπ1, one_mul]
  set c := π ⬝ᵥ f
  set g : Z → ℝ := f - fun _ => c
  have hQv : ∀ v : Z → ℝ, Q *ᵥ v = fun _ => π ⬝ᵥ v := fun v => by
    funext z; simp [mulVec, dotProduct, hQ]
  have hg0 : π ⬝ᵥ g = 0 := by
    simp only [g, dotProduct_sub]
    have : π ⬝ᵥ (fun _ => c) = c := by simp [dotProduct, ← Finset.sum_mul, hπ1]
    rw [this, sub_self]
  have hu : g - Q *ᵥ g = f - fun _ => π ⬝ᵥ f := by
    rw [hQv, hg0]; funext z; simp [g, c]
  have hlim := asymVar_tendsto hsto hirr hinv hμ f hu
  convert hlim using 2
  rw [asymVar_eq hinv, hQv, hg0]
  simp only [g, c, dotProduct, Pi.sub_apply, Pi.mul_apply, mul_zero, sub_zero]
  have e : ∀ z, π z * (f z - ∑ w, π w * f w) ^ 2 =
      π z * f z ^ 2 - 2 * (∑ w, π w * f w) * (π z * f z) + (∑ w, π w * f w) ^ 2 * π z := by
    intro z; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ1]
  ring

set_option linter.unusedSimpArgs false in
/-- **Long-run variance of the unemployment rate**: for the two-state worker
chain, the realized unemployment rate has asymptotic variance
`u*(1 − u*)(1 + λ)/(1 − λ)` with `u* = s/(s + φ)` and `λ = 1 − s − φ`. -/
theorem employment_asymVar {s φ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : 0 < φ) (hf1 : φ ≤ 1)
    {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    Tendsto (fun n : ℕ =>
        Ex (employment s φ) μ n (fun x =>
          (pathSum (fun z => if z = 1 then 1 else 0) n x - ((n : ℝ) + 1) * (s / (s + φ))) ^ 2) /
          ((n : ℝ) + 1))
      atTop (𝓝 (s / (s + φ) * (1 - s / (s + φ)) * (1 + (1 - s - φ)) / (1 - (1 - s - φ)))) := by
  have hsf : 0 < s + φ := by linarith
  have hne : s + φ ≠ 0 := hsf.ne'
  have hQ := employment_isStochastic hs.le hs1 hf.le hf1
  have hπ := (employment_stationary hs hs1 hf hf1).1
  have hval : employmentDist s φ ⬝ᵥ (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) =
      s / (s + φ) := by
    simp [employmentDist, dotProduct]
  -- the Poisson solution `u = g/(s + φ)`, `g` the centred indicator
  set u : Fin 2 → ℝ := ![-(s / (s + φ)) / (s + φ), (φ / (s + φ)) / (s + φ)]
  have hu : u - employment s φ *ᵥ u =
      (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) -
        fun _ => employmentDist s φ ⬝ᵥ (fun z : Fin 2 => if z = 1 then (1 : ℝ) else 0) := by
    rw [hval]
    funext z
    fin_cases z <;>
      · simp [u, employment, mulVec, dotProduct, Fin.sum_univ_two]
        field_simp
        ring
  have hlim := asymVar_tendsto hQ (employment_isIrreducible hs hf) hπ hμ _ hu
  rw [hval] at hlim
  convert hlim using 2
  simp only [asymVar, condVar, employmentDist, u, employment, mulVec, dotProduct, Fin.sum_univ_two]
  simp
  rw [show (1 : ℝ) - (1 - s - φ) = s + φ by ring]
  field_simp
  ring

set_option linter.unusedSimpArgs false in
/-- **The periodic flip chain has zero asymptotic variance.** Trivially so: on
every path `|pathSum − (n+1)/2| ≤ 1/2` (cf. `MarkovLLN.flip_lln`). -/
theorem flip_asymVar {μ : Fin 2 → ℝ} (hμ : μ ∈ Distributions (Fin 2)) :
    Tendsto (fun n : ℕ =>
        Ex flipChain μ n (fun x =>
          (pathSum (fun z => if z = 0 then 1 else 0) n x - ((n : ℝ) + 1) * (1 / 2)) ^ 2) /
          ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  have hval : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ (fun z : Fin 2 => if z = 0 then (1 : ℝ) else 0) =
      1 / 2 := by
    simp [dotProduct]
  set u : Fin 2 → ℝ := ![1 / 4, -(1 / 4)]
  have hu : u - flipChain *ᵥ u =
      (fun z : Fin 2 => if z = 0 then (1 : ℝ) else 0) -
        fun _ =>
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ (fun z : Fin 2 => if z = 0 then (1 : ℝ) else 0) := by
    rw [hval]
    funext z
    fin_cases z <;> · simp [u, flipChain, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hlim := asymVar_tendsto flip_isStochastic flip_isIrreducible flip_invariant.1 hμ _ hu
  rw [hval] at hlim
  convert hlim using 2
  simp [asymVar, condVar, u, flipChain, mulVec, dotProduct, Fin.sum_univ_two]

end MarkovVar
end Econ
