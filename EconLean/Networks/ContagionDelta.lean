/-
# Weakly connected islands (δ > 0) protect the unshocked island

Reference. D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi (2015), "Systemic
Risk and Stability in Financial Networks", *AER* 105(2) (AOT): in
δ-connected networks, where groups of banks owe only a small fraction δ of
their debts outside their group, large shocks stay contained, so for large
shocks such networks are more stable than the complete network (cited
descriptively; result numbers not checked). `ContagionIslands.lean` treated
the disconnected limit δ = 0; here `δ > 0`.

Same clearing model as `Contagion.lean`. The **δ-island network** has banks
`Fin 2 × Fin (n + 2)`: each bank owes `(1 − δ) y` in total to the other banks
of its island, split equally (`(1 − δ) y/(n + 1)` each), and `δ y` to the
other island, split equally (`δ y/(n + 2)` to each bank there); total debts
are `y`. Buffers are `c₀ > 0` except bank `(0, 0)`, hit by a shock `ε` of any
size.

**Results.**
* `exists_clearing`: every network with nonnegative debts has a clearing
  vector (Knaster–Tarski, as in `EisenbergNoe.lean`, now with senior debts).
* `deltaIslands_protects`: if `0 < δ ≤ 1` and `δ y ≤ c₀` (cross-island debt
  no larger than a bank's buffer), then in **every** clearing vector every
  bank of island `1` pays in full, whatever the shock to island `0`. (`δ y`
  is a bank's total claim on the other island, so the condition says that
  claim does not exceed its buffer: close to the simplest possible
  sufficient condition.)
* `deltaIslands_beat_complete`: hence for `ε > 2(n + 2) c₀` and
  `(2n + 3) c₀ < y`, every clearing vector of the complete network on all
  `2(n + 2)` banks has every bank in default, while the δ-island network has
  a clearing vector (as does the complete network) and in each of them at
  least the `n + 2` banks of island
  `1` pay in full.

The condition `δ y ≤ c₀` is a simple sufficient condition, not AOT's sharp
one; what happens inside the shocked island is not characterized, and AOT's
general δ-connected networks (many groups, unequal links) are not formalized.
-/
module

public import EconLean.Networks.ContagionIslands

@[expose] public section

namespace Econ

namespace Contagion

open Finset

/-! ### Existence of a clearing vector -/

section Existence

variable {ι : Type*} [Fintype ι] (L : ι → ι → ℝ) (c : ι → ℝ)

theorem pbar_nonneg (hL : ∀ i j, 0 ≤ L i j) (i : ι) : 0 ≤ pbar L i :=
  sum_nonneg fun j _ => hL i j

theorem Φ_mono (hL : ∀ i j, 0 ≤ L i j) {x x' : ι → ℝ} (h : x ≤ x') : Φ L c x ≤ Φ L c x' :=
  fun i => by
    have := sum_le_sum fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (h j)
      (div_nonneg (hL j i) (pbar_nonneg L hL j))
    unfold Φ inflow rel
    exact min_le_min_left _ (max_le_max le_rfl (by linarith))

theorem Φ_nonneg (hL : ∀ i j, 0 ≤ L i j) (x : ι → ℝ) : 0 ≤ Φ L c x := fun i =>
  le_min (pbar_nonneg L hL i) (le_max_left _ _)

/-- **Existence** (Knaster–Tarski): every network with nonnegative debts has a
clearing vector. -/
theorem exists_clearing (hL : ∀ i j, 0 ≤ L i j) : ∃ x, IsClearing L c x := by
  set A : Set (ι → ℝ) := {x | 0 ≤ x ∧ x ≤ Φ L c x}
  have h0A : (0 : ι → ℝ) ∈ A := ⟨le_rfl, Φ_nonneg L c hL 0⟩
  have hbdd : ∀ i, BddAbove ((fun x : ι → ℝ => x i) '' A) := fun i =>
    ⟨pbar L i, by rintro _ ⟨x, hx, rfl⟩; exact (hx.2 i).trans (min_le_left _ _)⟩
  have hne : ∀ i, ((fun x : ι → ℝ => x i) '' A).Nonempty := fun i => ⟨_, 0, h0A, rfl⟩
  set s : ι → ℝ := fun i => sSup ((fun x : ι → ℝ => x i) '' A)
  have hle : ∀ x ∈ A, x ≤ s := fun x hx i => le_csSup (hbdd i) ⟨x, hx, rfl⟩
  have hs : s ≤ Φ L c s := fun i =>
    csSup_le (hne i) (by
      rintro _ ⟨x, hx, rfl⟩; exact (hx.2 i).trans (Φ_mono L c hL (hle x hx) i))
  have hΦs : Φ L c s ∈ A := ⟨Φ_nonneg L c hL s, Φ_mono L c hL hs⟩
  exact ⟨s, le_antisymm (hle _ hΦs) hs⟩

end Existence

/-! ### δ-islands -/

/-- Two islands: within an island a complete network with total debts
`(1 − δ) y`, across islands `δ y/(n + 2)` to each bank of the other island. -/
noncomputable def deltaIslands (n : ℕ) (y δ : ℝ) :
    Fin 2 × Fin (n + 2) → Fin 2 × Fin (n + 2) → ℝ :=
  fun p q => if p.1 = q.1 then complete n ((1 - δ) * y) p.2 q.2 else δ * y / (n + 2)

theorem deltaIslands_nonneg {n : ℕ} {y δ : ℝ} (hy : 0 ≤ y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p q : Fin 2 × Fin (n + 2)) : 0 ≤ deltaIslands n y δ p q := by
  unfold deltaIslands complete
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (by linarith) hy) (by positivity)
  · exact div_nonneg (mul_nonneg hδ0 hy) (by positivity)

theorem deltaIslands_pbar (n : ℕ) (y δ : ℝ) (p : Fin 2 × Fin (n + 2)) :
    pbar (deltaIslands n y δ) p = y := by
  unfold pbar
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain ⟨a, i⟩ := p
  have hc := complete_pbar n ((1 - δ) * y) i
  unfold pbar at hc
  have hconst : ∑ _j : Fin (n + 2), δ * y / (n + 2) = δ * y := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  fin_cases a <;> simp [deltaIslands, hc, hconst] <;> ring

/-- **Weak cross-links protect the other island**: if `0 < δ ≤ 1` and
`δ y ≤ c₀`, every bank of island `1` pays in full in every clearing vector,
whatever the shock to bank `(0, 0)`. -/
theorem deltaIslands_protects {n : ℕ} {y c₀ δ ε : ℝ} (hy : 0 < y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : δ * y ≤ c₀) (x : Fin 2 × Fin (n + 2) → ℝ)
    (hx : IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x) (i : Fin (n + 2)) :
    x (1, i) = y := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hxp : ∀ p, x p =
      min y (max 0 (islandShock n c₀ ε p + inflow (deltaIslands n y δ) x p)) :=
    fun p => by
      conv_lhs => rw [← hx]
      unfold Φ; rw [deltaIslands_pbar]
  have hx0 : ∀ p, 0 ≤ x p := fun p => by rw [hxp p]; exact le_min hy.le (le_max_left _ _)
  have hxy : ∀ p, x p ≤ y := fun p => by rw [hxp p]; exact min_le_left _ _
  obtain ⟨jm, -, hjm⟩ := exists_min_image univ (fun j : Fin (n + 2) => x (1, j)) univ_nonempty
  set m := x (1, jm)
  -- inflow to an island-1 bank is at least `(1 − δ) m`
  have hin : ∀ k : Fin (n + 2), (1 - δ) * m ≤ inflow (deltaIslands n y δ) x (1, k) := by
    intro k
    unfold inflow rel
    simp only [deltaIslands_pbar]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : 0 ≤ ∑ j : Fin (n + 2), deltaIslands n y δ (0, j) (1, k) / y * x (0, j) :=
      sum_nonneg fun j _ => mul_nonneg (div_nonneg (deltaIslands_nonneg hy.le hδ0.le hδ1 _ _)
        hy.le) (hx0 _)
    have h1 : ∑ j : Fin (n + 2), (if j = k then 0 else (1 - δ) / (n + 1) * m) ≤
        ∑ j : Fin (n + 2), deltaIslands n y δ (1, j) (1, k) / y * x (1, j) := by
      refine sum_le_sum fun j _ => ?_
      simp only [deltaIslands, complete, ite_true]
      by_cases hj : j = k
      · simp [hj]
      · simp only [hj, ite_false]
        have : (1 - δ) * y / (n + 1) / y = (1 - δ) / (n + 1) := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left (hjm j (mem_univ j)) (div_nonneg (by linarith) hn.le)
    have h2 : ∑ j : Fin (n + 2), (if j = k then (0 : ℝ) else (1 - δ) / (n + 1) * m) =
        (1 - δ) * m := by
      have : ∀ j : Fin (n + 2), (if j = k then (0 : ℝ) else (1 - δ) / (n + 1) * m) =
          (1 - δ) / (n + 1) * m - if j = k then (1 - δ) / (n + 1) * m else 0 := fun j => by
        split_ifs <;> ring
      simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq', mem_univ, ite_true]
      push_cast
      field_simp
      ring
    linarith
  have hm : y ≤ m := by
    by_contra hlt
    push Not at hlt
    have h := hxp (1, jm)
    simp only [islandShock, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    rcases min_choice y (max 0 (c₀ + inflow (deltaIslands n y δ) x (1, jm))) with h' | h'
    · exact absurd (h.trans h') hlt.ne
    · have h2 : c₀ + inflow (deltaIslands n y δ) x (1, jm) ≤ m :=
        (le_max_right _ _).trans (le_of_eq (h.trans h').symm)
      have h3 := hin jm
      -- `m ≥ c₀ + (1 − δ) m`, so `δ m ≥ c₀ ≥ δ y`, i.e. `m ≥ y`
      have : δ * y < δ * m := by nlinarith
      nlinarith
  exact le_antisymm (hxy _) (hm.trans (hjm i (mem_univ i)))

/-- **δ-islands beat the complete network for very large shocks** (AOT): with
`2(n + 2)` banks, `(2n + 3) c₀ < y`, `ε > 2(n + 2) c₀`, `0 < δ ≤ 1` and
`δ y ≤ c₀`, every clearing vector of the complete network has every bank in
default, while the δ-island network has a clearing vector and in every one of
them the `n + 2` banks of island `1` pay in full. -/
theorem deltaIslands_beat_complete {n : ℕ} {y c₀ δ ε : ℝ} (hc : 0 < c₀)
    (hy : ((2 * n + 2 : ℕ) + 1 : ℝ) * c₀ < y) (hε : ((2 * n + 2 : ℕ) + 2 : ℝ) * c₀ < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : δ * y ≤ c₀) :
    IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) (largeVec (2 * n + 2) c₀) ∧
    (∀ x, IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) x →
        ∀ k, x k < pbar (complete (2 * n + 2) y) k) ∧
      (∃ x, IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x) ∧
      ∀ x, IsClearing (deltaIslands n y δ) (islandShock n c₀ ε) x →
        ∀ i, x (1, i) = pbar (deltaIslands n y δ) (1, i) := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  refine ⟨(complete_large_unique hc hy hε _).2 rfl, fun x hx k => ?_,
    exists_clearing _ _ (deltaIslands_nonneg hy0.le hδ0.le hδ1),
    fun x hx i => ?_⟩
  · rw [(complete_large_unique hc hy hε x).1 hx]
    exact complete_large_all_default hc hy k
  · rw [deltaIslands_pbar]
    exact deltaIslands_protects hy0 hδ0 hδ1 hδ x hx i

end Contagion

end Econ
