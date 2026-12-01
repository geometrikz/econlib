/-
# Public goods in networks: equilibrium structure and the star

Reference. Y. Bramoullé and R. Kranton (2007), "Public Goods in Networks",
*Journal of Economic Theory* 135(1) (BK); M. O. Jackson (2008), *Social and
Economic Networks*, §9.5 (cited descriptively; result numbers not checked
against the text).

Same model as `PublicGoods.lean`: effort `xᵢ ≥ 0`, payoff
`b(xᵢ + sᵢ) − c xᵢ` with `sᵢ` the neighbours' total effort, and
`y ↦ b(y) − c y` single-peaked at `e > 0`.

**Results.**
* `nash_cover`: in every Nash equilibrium each agent's neighbourhood
  (itself included) provides at least `e`; `nash_active`: an agent with
  positive effort gets exactly `e`.
* `nash_full_indep`: agents contributing the full amount `e` are never
  linked to each other, and `nash_full_nbr`: their neighbours contribute
  nothing.
* `bot_isNash_iff`: in the empty network the unique equilibrium has every
  agent contribute `e`.
* `star_isNash_iff`: in a star with `k ≥ 2` peripheral agents there are
  exactly two equilibria, both specialized: the centre contributes `e` and
  the periphery nothing, or the reverse. (With `k = 1` the star is the
  two-agent complete network (`star_one_eq_top`), which has a continuum of
  equilibria by `complete_isNash_iff`.)
-/
module

public import EconLean.Networks.PublicGoods
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace Econ

namespace PublicGoodsNetwork

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Coverage**: every neighbourhood provides at least `e`. -/
theorem nash_cover {b : ℝ → ℝ} {c e : ℝ} (hf : SinglePeaked (fun z => b z - c * z) e)
    {x : V → ℝ} (h : IsNash G b c x) (i : V) : e ≤ x i + nbrSum G x i := by
  have := ((isNash_iff hf x).1 h i)
  have h2 : e - nbrSum G x i ≤ x i := this ▸ le_max_right _ _
  linarith

/-- An agent with positive effort gets exactly `e` from its neighbourhood. -/
theorem nash_active {b : ℝ → ℝ} {c e : ℝ} (hf : SinglePeaked (fun z => b z - c * z) e)
    {x : V → ℝ} (h : IsNash G b c x) {i : V} (hi : 0 < x i) : x i + nbrSum G x i = e := by
  have h1 := (isNash_iff hf x).1 h i
  rcases le_total 0 (e - nbrSum G x i) with h2 | h2
  · rw [max_eq_right h2] at h1; linarith
  · rw [max_eq_left h2] at h1; linarith

/-- Neighbours of a full contributor contribute nothing. -/
theorem nash_full_nbr {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) {x : V → ℝ} (h : IsNash G b c x) {i j : V}
    (hi : x i = e) (hij : G.Adj i j) : x j = 0 := by
  have hx := h.1
  have hs : nbrSum G x i = 0 := by
    have := nash_active hf h (by rw [hi]; exact he)
    linarith
  have hle : x j ≤ nbrSum G x i :=
    single_le_sum (fun l _ => hx l) ((G.mem_neighborFinset i j).2 hij)
  exact le_antisymm (hs ▸ hle) (hx j)

/-- **Full contributors form an independent set.** -/
theorem nash_full_indep {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) {x : V → ℝ} (h : IsNash G b c x) {i j : V}
    (hi : x i = e) (hj : x j = e) : ¬ G.Adj i j := fun hij => by
  have := nash_full_nbr he hf h hi hij
  linarith

/-- **Empty network**: everyone contributes `e`. -/
theorem bot_isNash_iff {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : V → ℝ) :
    IsNash (⊥ : SimpleGraph V) b c x ↔ x = fun _ => e := by
  have hs : ∀ i, nbrSum (⊥ : SimpleGraph V) x i = 0 := fun i => by
    unfold nbrSum
    exact sum_eq_zero fun j hj => by simp at hj
  rw [isNash_iff hf]
  simp only [hs, sub_zero, max_eq_right he.le]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- The star on `Fin (k + 1)` with centre `0`. -/
def star (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k : ℕ) : DecidableRel (star k).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))

theorem star_nbr_zero (k : ℕ) : (star k).neighborFinset 0 = univ.erase 0 := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, mem_erase]
  simp [star, eq_comm]

theorem star_nbr_leaf {k : ℕ} {l : Fin (k + 1)} (hl : l ≠ 0) :
    (star k).neighborFinset l = {0} := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, mem_singleton]
  show l ≠ j ∧ (l = 0 ∨ j = 0) ↔ j = 0
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h hl
    · exact h
  · rintro rfl; exact ⟨hl, Or.inr rfl⟩

/-- With one peripheral agent the star is the complete network on two agents. -/
theorem star_one_eq_top : star 1 = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star]

/-- **The star with `k ≥ 2` peripheral agents has exactly two equilibria**:
centre-only or periphery-only contribution. -/
theorem star_isNash_iff {k : ℕ} (hk : 2 ≤ k) {b : ℝ → ℝ} {c e : ℝ} (he : 0 < e)
    (hf : SinglePeaked (fun z => b z - c * z) e) (x : Fin (k + 1) → ℝ) :
    IsNash (star k) b c x ↔ x = spec e {0} ∨ x = spec e (univ.erase 0) := by
  constructor
  · intro h
    have hx := h.1
    have hb := (isNash_iff hf x).1 h
    have hleaf : ∀ l, l ≠ 0 → x l = max 0 (e - x 0) := fun l hl => by
      rw [hb l]; unfold nbrSum; rw [star_nbr_leaf hl, sum_singleton]
    have hc : x 0 = max 0 (e - ∑ l ∈ univ.erase 0, x l) := by
      rw [hb 0]; unfold nbrSum; rw [star_nbr_zero]
    rcases le_or_gt e (x 0) with h0 | h0
    · -- the centre covers everyone
      left
      have hl0 : ∀ l, l ≠ 0 → x l = 0 := fun l hl => by
        rw [hleaf l hl, max_eq_left (by linarith)]
      have hT : ∑ l ∈ univ.erase 0, x l = 0 :=
        sum_eq_zero fun l hl => hl0 l (ne_of_mem_erase hl)
      have hx0 : x 0 = e := by rw [hc, hT, sub_zero, max_eq_right he.le]
      funext i
      by_cases hi : i = 0
      · subst hi; simp [spec, hx0]
      · simp [spec, hi, hl0 i hi]
    · right
      have hlv : ∀ l, l ≠ 0 → x l = e - x 0 := fun l hl => by
        rw [hleaf l hl, max_eq_right (by linarith)]
      have hT : ∑ l ∈ univ.erase 0, x l = k * (e - x 0) := by
        rw [sum_congr rfl fun l hl => hlv l (ne_of_mem_erase hl), sum_const,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hx0 : x 0 = 0 := by
        rw [hT] at hc
        rcases le_total 0 (e - k * (e - x 0)) with h2 | h2
        · rw [max_eq_right h2] at hc
          have : ((k : ℝ) - 1) * (e - x 0) = 0 := by linarith
          rcases mul_eq_zero.1 this with h3 | h3
          · linarith
          · linarith [hx 0]
        · rw [max_eq_left h2] at hc; exact hc
      funext i
      by_cases hi : i = 0
      · subst hi; simp [spec, hx0]
      · simp [spec, hi, hlv i hi, hx0]
  · have hk1 : (1 : Fin (k + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      rw [Fin.val_one', Fin.val_zero] at this
      have : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    rintro (rfl | rfl)
    · refine (spec_isNash_iff he hf _).2
        ⟨fun i hi j hj hij => ?_, fun i hi => ⟨0, by simp, ?_⟩⟩
      · simp only [mem_singleton] at hi hj; subst hi hj; exact hij.1 rfl
      · simp only [mem_singleton] at hi; exact ⟨hi, Or.inr rfl⟩
    · refine (spec_isNash_iff he hf _).2 ⟨fun i hi j hj hij => ?_, fun i hi => ⟨1, ?_, ?_⟩⟩
      · rcases hij.2 with h | h
        · exact (ne_of_mem_erase hi) h
        · exact (ne_of_mem_erase hj) h
      · exact mem_erase.2 ⟨hk1, mem_univ _⟩
      · have : i = 0 := by simpa using hi
        subst this; exact ⟨hk1.symm, Or.inl rfl⟩

end PublicGoodsNetwork

end Econ
