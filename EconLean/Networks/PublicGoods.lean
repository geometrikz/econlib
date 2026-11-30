/-
# Public goods in networks: specialized equilibria (Bramoullé–Kranton)

Reference. Y. Bramoullé and R. Kranton (2007), "Public Goods in Networks",
*Journal of Economic Theory* 135(1) (BK); M. O. Jackson (2008), *Social and
Economic Networks*, §9.5 (cited descriptively; result numbers not checked
against the text).

**Model.** Agents `V` (finite) on a simple graph `G`. Agent `i` chooses effort
`xᵢ ≥ 0`; efforts of neighbours are perfect substitutes:
`Uᵢ(x) = b(xᵢ + sᵢ) − c xᵢ`, where `sᵢ = ∑_{j ∈ N(i)} xⱼ`. The benefit net of
cost, `f(y) = b(y) − c y`, is **single-peaked** at `e` (`SinglePeaked`:
strictly increasing on `[0, e]`, strictly decreasing on `[e, ∞)`); BK assume
`b` increasing and strictly concave with `b'(e) = c > 0`, which implies this for
`e > 0`. Only single-peakedness is used; `b` need not be increasing.
A **Nash equilibrium** is a profile `x ≥ 0` from which no agent gains by
changing its own effort to any other `y ≥ 0`.

**Results.**
* `isNash_iff`: `x` is a Nash equilibrium iff `xᵢ = max 0 (e − sᵢ)` for
  every `i` (BK's characterization: either `sᵢ ≥ e` and `xᵢ = 0`, or
  `xᵢ = e − sᵢ`). This holds for every `e`; the other results assume `e > 0`.
* `spec_isNash_iff`: a **specialized** profile (`xᵢ = e` for `i ∈ S`, `0`
  otherwise) is Nash iff `S` is a maximal independent set of `G` (BK
  Theorem 1).
* `exists_spec_nash`: a specialized Nash equilibrium always exists, as every
  graph has a maximal independent set.
* `complete_isNash_iff`: in the complete network with at least one agent, `x`
  is Nash iff `x ≥ 0` and `∑ xᵢ = e`; with at least two agents, equilibria
  need not be specialized and form a continuum.
* `quadratic_singlePeaked`: the single-peakedness hypothesis is satisfiable,
  e.g. `b(y) = c y − (y − e)²` (this `b` is not increasing everywhere, so it
  witnesses the weaker hypothesis used here, not BK's full assumptions).

Not formalized: BK's stability results (stable equilibria are specialized,
with independence number conditions) and welfare comparisons.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Econ

namespace PublicGoodsNetwork

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total effort of `i`'s neighbours. -/
def nbrSum (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ G.neighborFinset i, x j

/-- Payoff `b(xᵢ + sᵢ) − c xᵢ`. -/
def payoff (b : ℝ → ℝ) (c : ℝ) (x : V → ℝ) (i : V) : ℝ :=
    b (x i + nbrSum G x i) - c * x i

/-- Nash equilibrium over nonnegative efforts. -/
def IsNash (b : ℝ → ℝ) (c : ℝ) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    ∀ i (y : ℝ), 0 ≤ y → payoff G b c (Function.update x i y) i ≤ payoff G b c x i

/-- Single-peakedness of `f` on `[0, ∞)` at `e`. -/
def SinglePeaked (f : ℝ → ℝ) (e : ℝ) : Prop :=
  StrictMonoOn f (Set.Icc 0 e) ∧ StrictAntiOn f (Set.Ici e)

variable {G}

theorem nbrSum_update (x : V → ℝ) (i : V) (y : ℝ) :
    nbrSum G (Function.update x i y) i = nbrSum G x i := by
  unfold nbrSum
  refine sum_congr rfl fun j hj => ?_
  have : j ≠ i := fun h => by
    rw [SimpleGraph.mem_neighborFinset, h] at hj; exact G.irrefl hj
  rw [Function.update_of_ne this]

omit [DecidableEq V] in
theorem nbrSum_nonneg {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ nbrSum G x i :=
  sum_nonneg fun j _ => hx j

omit [DecidableEq V] in
theorem payoff_eq (b : ℝ → ℝ) (c : ℝ) (x : V → ℝ) (i : V) :
    payoff G b c x i = (b (x i + nbrSum G x i) - c * (x i + nbrSum G x i)) + c * nbrSum G x i := by
  unfold payoff; ring

theorem max_sub_add (s e : ℝ) : max 0 (e - s) + s = max s e := by
  rcases le_total s e with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- On `[s, ∞)` with `s ≥ 0`, a single-peaked `f` is maximized exactly at
`max s e`. -/
theorem singlePeaked_le {f : ℝ → ℝ} {e s z : ℝ} (hf : SinglePeaked f e) (hs : 0 ≤ s)
    (hz : s ≤ z) : f z ≤ f (max s e) := by
  rcases le_total s e with hse | hse
  · rw [max_eq_right hse]
    rcases le_total z e with hze | hze
    · exact hf.1.monotoneOn ⟨hs.trans hz, hze⟩ ⟨hs.trans hse, le_rfl⟩ hze
    · exact hf.2.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hze) hze
  · rw [max_eq_left hse]
    exact hf.2.antitoneOn (Set.mem_Ici.2 hse) (Set.mem_Ici.2 (hse.trans hz)) hz

theorem singlePeaked_lt {f : ℝ → ℝ} {e s z : ℝ} (hf : SinglePeaked f e) (hs : 0 ≤ s)
    (hz : s ≤ z) (hne : z ≠ max s e) : f z < f (max s e) := by
  rcases le_total s e with hse | hse
  · rw [max_eq_right hse] at hne ⊢
    rcases lt_or_gt_of_ne hne with hze | hze
    · exact hf.1 ⟨hs.trans hz, hze.le⟩ ⟨hs.trans hse, le_rfl⟩ hze
    · exact hf.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hze.le) hze
  · rw [max_eq_left hse] at hne ⊢
    exact hf.2 (Set.mem_Ici.2 hse) (Set.mem_Ici.2 (hse.trans hz)) (lt_of_le_of_ne hz (Ne.symm hne))

/-- **Nash equilibria are best-response profiles**: `xᵢ = max 0 (e − sᵢ)`. -/
theorem isNash_iff {b : ℝ → ℝ} {c e : ℝ} (hf : SinglePeaked (fun z => b z - c * z) e)
    (x : V → ℝ) : IsNash G b c x ↔ ∀ i, x i = max 0 (e - nbrSum G x i) := by
  constructor
  · rintro ⟨hx, hN⟩ i
    have hs := nbrSum_nonneg (G := G) hx i
    by_contra hne
    have hlt := singlePeaked_lt hf hs (z := x i + nbrSum G x i) (by linarith [hx i])
      (fun h => hne (by have := max_sub_add (nbrSum G x i) e; linarith))
    have h1 := hN i (max 0 (e - nbrSum G x i)) (le_max_left _ _)
    rw [payoff_eq, payoff_eq, nbrSum_update, Function.update_self] at h1
    rw [max_sub_add] at h1
    linarith
  · intro h
    have hx : ∀ i, 0 ≤ x i := fun i => by rw [h i]; exact le_max_left _ _
    refine ⟨hx, fun i y hy => ?_⟩
    have hs := nbrSum_nonneg (G := G) hx i
    rw [payoff_eq, payoff_eq, nbrSum_update, Function.update_self]
    have hmax : x i + nbrSum G x i = max (nbrSum G x i) e := by
      rw [h i, max_sub_add]
    have h1 := singlePeaked_le hf hs (z := y + nbrSum G x i) (by linarith)
    rw [hmax]
    linarith

/-- The specialized profile: `e` on `S`, `0` elsewhere. -/
def spec (e : ℝ) (S : Finset V) : V → ℝ := fun i => if i ∈ S then e else 0

/-- Maximal independent set. -/
def IsMaximalIndep (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) ∧ ∀ i ∉ S, ∃ j ∈ S, G.Adj i j

theorem nbrSum_spec (e : ℝ) (S : Finset V) (i : V) :
    nbrSum G (spec e S) i = ((G.neighborFinset i).filter (· ∈ S)).card * e := by
  unfold nbrSum spec
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

/-- **Bramoullé–Kranton Theorem 1**: a specialized profile is Nash iff its
specialists form a maximal independent set. -/
theorem spec_isNash_iff {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (S : Finset V) :
    IsNash G b c (spec e S) ↔ IsMaximalIndep G S := by
  rw [isNash_iff hf]
  simp only [nbrSum_spec]
  constructor
  · intro h
    refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · have h1 := h i
      simp only [spec, hi, ↓reduceIte] at h1
      have hk : 1 ≤ ((G.neighborFinset i).filter (· ∈ S)).card :=
        card_pos.2 ⟨j, mem_filter.2 ⟨(G.mem_neighborFinset i j).2 hij, hj⟩⟩
      have hk' : (1 : ℝ) ≤ ((G.neighborFinset i).filter (· ∈ S)).card := by exact_mod_cast hk
      have : e - ((G.neighborFinset i).filter (· ∈ S)).card * e ≤ 0 := by nlinarith
      rw [max_eq_left this] at h1
      linarith
    · have h1 := h i
      simp only [spec, hi, ↓reduceIte] at h1
      by_contra hno
      push Not at hno
      have hk : ((G.neighborFinset i).filter (· ∈ S)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj hjS
        exact hno j hjS ((G.mem_neighborFinset i j).1 hj)
      rw [hk] at h1
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h1
      rw [max_eq_right he.le] at h1
      linarith
  · rintro ⟨hind, hmax⟩ i
    by_cases hi : i ∈ S
    · have hk : ((G.neighborFinset i).filter (· ∈ S)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj hjS
        exact hind i hi j hjS ((G.mem_neighborFinset i j).1 hj)
      simp only [spec, hi, ↓reduceIte, hk, Nat.cast_zero, zero_mul, sub_zero]
      exact (max_eq_right he.le).symm
    · obtain ⟨j, hjS, hij⟩ := hmax i hi
      have hk : 1 ≤ ((G.neighborFinset i).filter (· ∈ S)).card :=
        card_pos.2 ⟨j, mem_filter.2 ⟨(G.mem_neighborFinset i j).2 hij, hjS⟩⟩
      have hk' : (1 : ℝ) ≤ ((G.neighborFinset i).filter (· ∈ S)).card := by exact_mod_cast hk
      have : e - ((G.neighborFinset i).filter (· ∈ S)).card * e ≤ 0 := by nlinarith
      simp only [spec, hi, ↓reduceIte]
      exact (max_eq_left this).symm

/-- Every finite simple graph has a maximal independent set. -/
theorem exists_maximalIndep (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S, IsMaximalIndep G S := by
  classical
  let P := (univ : Finset V).powerset.filter fun S => ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j
  have hP : P.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image P card hP
  have hind := (mem_filter.1 hS).2
  refine ⟨S, hind, fun i hi => ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert i S ∈ P := by
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl hab
    · exact hno b hb hab
    · exact hno a ha hab.symm
    · exact hind a ha b hb hab
  have := hmax _ hins
  rw [card_insert_of_notMem hi] at this
  omega

/-- **A specialized Nash equilibrium always exists.** -/
theorem exists_spec_nash {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) :
    ∃ S : Finset V, IsNash G b c (spec e S) := by
  obtain ⟨S, hS⟩ := exists_maximalIndep G
  exact ⟨S, (spec_isNash_iff he hf S).2 hS⟩

/-- **The complete network**: Nash iff `x ≥ 0` and total effort is `e`. -/
theorem complete_isNash_iff [Nonempty V] {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : V → ℝ) :
    IsNash (⊤ : SimpleGraph V) b c x ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = e := by
  have hs : ∀ i, nbrSum (⊤ : SimpleGraph V) x i = (∑ j, x j) - x i := fun i => by
    unfold nbrSum
    rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ i)]
    congr 2
    ext j
    simp [ne_comm]
  rw [isNash_iff hf]
  simp only [hs]
  constructor
  · intro h
    have hx : ∀ i, 0 ≤ x i := fun i => by rw [h i]; exact le_max_left _ _
    refine ⟨hx, ?_⟩
    by_cases hpos : ∃ i, 0 < x i
    · obtain ⟨i, hi⟩ := hpos
      have h1 := h i
      rcases le_total 0 (e - ((∑ j, x j) - x i)) with h2 | h2
      · rw [max_eq_right h2] at h1; linarith
      · rw [max_eq_left h2] at h1; linarith
    · push Not at hpos
      obtain ⟨i⟩ := ‹Nonempty V›
      have h0 : ∀ j, x j = 0 := fun j => le_antisymm (hpos j) (hx j)
      have h1 := h i
      simp only [h0, sum_const_zero, sub_zero] at h1
      rw [max_eq_right he.le] at h1
      linarith
  · rintro ⟨hx, hsum⟩ i
    rw [hsum, sub_sub_cancel, max_eq_right (hx i)]

/-- Non-vacuity: `b(y) = c y − (y − e)²` gives a single-peaked net benefit. -/
theorem quadratic_singlePeaked (c e : ℝ) :
    SinglePeaked (fun z => (c * z - (z - e) ^ 2) - c * z) e := by
  constructor
  · intro y hy z hz hyz
    simp only [Set.mem_Icc] at hy hz
    simp only
    nlinarith
  · intro y hy z hz hyz
    simp only [Set.mem_Ici] at hy hz
    simp only
    nlinarith

end PublicGoodsNetwork

end Econ
