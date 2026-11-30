/-
# Weakly connected networks contain very large shocks

Reference. D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi (2015), "Systemic
Risk and Stability in Financial Networks", *AER* 105(2) (AOT): when shocks are
large, networks in which groups of banks are only weakly connected to each
other (their δ-connected networks) are more stable than the complete network
(cited descriptively; result numbers not checked). This file treats the
limiting case δ = 0: two disconnected "islands".

Same model as `Contagion.lean`. The **island network** has banks
`Fin 2 × Fin (n + 2)`: within each island the banks form a complete network
(each owes `y/(n+1)` to each other bank of its island), with no debts across
islands. All buffers are `c₀ > 0` except bank `(0, 0)`, hit by a shock `ε`.

**Results.**
* `islands_clearing_iff`: a payment vector clears the island network iff its
  restriction to each island clears that island's complete network.
* `complete_noshock_unique`: without shocks, the complete network's unique
  clearing vector has every bank paying in full.
* `islands_large_unique`: if `ε > (n + 2) c₀` and `(n + 1) c₀ < y`, the island
  network has a unique clearing vector: island `0` collapses (as in
  `complete_large_unique`), island `1` pays in full.
* `islands_beat_complete`: for a very large shock `ε > 2(n + 2) c₀` with
  `(2n + 3) c₀ < y`, every clearing vector of the complete network on all
  `2(n + 2)` banks has every bank in default, while in the island network
  exactly the `n + 2` banks of the shocked island default.

The threshold matters: for intermediate shocks `(n + 2) c₀ < ε ≤ 2(n + 2) c₀`
the ranking is reversed, since `complete_phase_transition` (applied to the
`2(n + 2)`-bank complete network) leaves only bank `0` in default there, while
the whole shocked island collapses. Only the disconnected case δ = 0 is
covered: there island `1` is untouched by construction, so nothing is said
about how small AOT's cross-links δ must be; their δ-connected networks are
not formalized.
-/
module

public import EconLean.Networks.ContagionRingLarge
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

namespace Contagion

open Finset

/-- Two disconnected islands, each a complete network of `n + 2` banks. -/
noncomputable def islands (n : ℕ) (y : ℝ) :
    Fin 2 × Fin (n + 2) → Fin 2 × Fin (n + 2) → ℝ :=
  fun p q => if p.1 = q.1 then complete n y p.2 q.2 else 0

/-- Buffers: bank `(0, 0)` hit by `ε`, all others `c₀`. -/
def islandShock (n : ℕ) (c₀ ε : ℝ) : Fin 2 × Fin (n + 2) → ℝ :=
  fun p => if p.1 = 0 then shocked c₀ ε p.2 else c₀

/-- Large-shock outcome: island `0` collapses, island `1` pays in full. -/
noncomputable def islandVec (n : ℕ) (y c₀ : ℝ) : Fin 2 × Fin (n + 2) → ℝ :=
  fun p => if p.1 = 0 then largeVec n c₀ p.2 else y

theorem islands_pbar (n : ℕ) (y : ℝ) (p : Fin 2 × Fin (n + 2)) :
    pbar (islands n y) p = pbar (complete n y) p.2 := by
  unfold pbar islands
  rw [Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem islands_inflow (n : ℕ) (y : ℝ) (x : Fin 2 × Fin (n + 2) → ℝ)
    (p : Fin 2 × Fin (n + 2)) :
    inflow (islands n y) x p = inflow (complete n y) (fun i => x (p.1, i)) p.2 := by
  unfold inflow rel
  rw [Fintype.sum_prod_type]
  simp only [islands_pbar]
  rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [islands, hb]) (by simp)]
  simp [islands]

/-- Clearing in the island network is clearing island by island. -/
theorem islands_clearing_iff (n : ℕ) (y : ℝ) (c x : Fin 2 × Fin (n + 2) → ℝ) :
    IsClearing (islands n y) c x ↔
      ∀ a, IsClearing (complete n y) (fun i => c (a, i)) (fun i => x (a, i)) := by
  have key : ∀ p, Φ (islands n y) c x p =
      Φ (complete n y) (fun i => c (p.1, i)) (fun i => x (p.1, i)) p.2 := fun p => by
    unfold Φ; rw [islands_pbar, islands_inflow]
  constructor
  · intro h a
    funext i
    have := congrFun h (a, i)
    rw [key] at this
    exact this
  · intro h
    funext p
    rw [key]
    exact congrFun (h p.1) p.2

/-- **No shock, complete network**: the unique clearing vector pays in full. -/
theorem complete_noshock_unique {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : 0 < y)
    (x : Fin (n + 2) → ℝ) :
    IsClearing (complete n y) (fun _ => c₀) x ↔ x = fun _ => y := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  constructor
  · intro hx
    have hxk : ∀ k, x k = min y (max 0 (c₀ + ((∑ j, x j) - x k) / (n + 1))) := fun k => by
      conv_lhs => rw [← hx]
      unfold Φ; rw [complete_pbar, complete_inflow n hy.ne']
    have hxy : ∀ k, x k ≤ y := fun k => by rw [hxk k]; exact min_le_left _ _
    obtain ⟨jm, -, hjm⟩ := exists_min_image univ x univ_nonempty
    have hSm : (n + 2) * x jm ≤ ∑ j, x j := by
      have := sum_le_sum fun j (_ : j ∈ univ) => hjm j (mem_univ j)
      simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    have hm : y ≤ x jm := by
      by_contra hlt
      push Not at hlt
      have h := hxk jm
      rcases min_choice y (max 0 (c₀ + ((∑ j, x j) - x jm) / (n + 1))) with h' | h'
      · exact absurd (h.trans h') hlt.ne
      · have h2 : c₀ + ((∑ j, x j) - x jm) / (n + 1) ≤ x jm :=
          (le_max_right _ _).trans (le_of_eq (h.trans h').symm)
        have h3 : x jm ≤ ((∑ j, x j) - x jm) / (n + 1) := by
          rw [le_div_iff₀ hn]; linarith
        linarith
    funext k
    exact le_antisymm (hxy k) (hm.trans (hjm k (mem_univ k)))
  · rintro rfl
    funext k
    unfold Φ
    rw [complete_pbar, complete_inflow n hy.ne']
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : ((n + 2) * y - y) / (n + 1) = y := by field_simp; ring
    rw [this, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- **Large shock, islands: the unique clearing vector** has island `0` collapse
and island `1` pay in full. -/
theorem islands_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin 2 × Fin (n + 2) → ℝ) :
    IsClearing (islands n y) (islandShock n c₀ ε) x ↔ x = islandVec n y c₀ := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  rw [islands_clearing_iff]
  constructor
  · intro h
    have h0 := (complete_large_unique hc hy hε _).1 (by simpa [islandShock] using h 0)
    have h1 := (complete_noshock_unique hc hy0 _).1 (by simpa [islandShock] using h 1)
    funext p
    obtain ⟨a, i⟩ := p
    fin_cases a
    · simpa [islandVec] using congrFun h0 i
    · simpa [islandVec] using congrFun h1 i
  · rintro rfl a
    fin_cases a
    · simpa [islandShock, islandVec] using (complete_large_unique hc hy hε _).2 rfl
    · simpa [islandShock, islandVec] using (complete_noshock_unique hc hy0 _).2 rfl

/-- **Islands beat the complete network for very large shocks** (AOT, δ = 0):
with `2(n + 2)` banks in total, `(2n + 3) c₀ < y` and `ε > 2(n + 2) c₀`, every
clearing vector of the complete network on all banks has every bank in default,
while the island network's (unique) clearing vector has exactly the banks of the
shocked island in default. -/
theorem islands_beat_complete {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀)
    (hy : ((2 * n + 2 : ℕ) + 1 : ℝ) * c₀ < y) (hε : ((2 * n + 2 : ℕ) + 2 : ℝ) * c₀ < ε) :
    (IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) (largeVec (2 * n + 2) c₀) ∧
      ∀ x, IsClearing (complete (2 * n + 2) y) (shocked c₀ ε) x →
        ∀ k, x k < pbar (complete (2 * n + 2) y) k) ∧
    IsClearing (islands n y) (islandShock n c₀ ε) (islandVec n y c₀) ∧
      ∀ x, IsClearing (islands n y) (islandShock n c₀ ε) x →
        ∀ p, (x p < pbar (islands n y) p ↔ p.1 = 0) := by
  have hcast : ((2 * n + 2 : ℕ) : ℝ) = 2 * n + 2 := by push_cast; ring
  rw [hcast] at hy hε
  have hy' : (n + 1) * c₀ < y := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hε' : (n + 2) * c₀ < ε := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hyb : ((2 * n + 2 : ℕ) + 1 : ℝ) * c₀ < y := by rw [hcast]; exact hy
  have hεb : ((2 * n + 2 : ℕ) + 2 : ℝ) * c₀ < ε := by rw [hcast]; exact hε
  refine ⟨⟨(complete_large_unique hc hyb hεb _).2 rfl, fun x hx k => ?_⟩,
    (islands_large_unique hc hy' hε' _).2 rfl, fun x hx p => ?_⟩
  · rw [(complete_large_unique hc hyb hεb x).1 hx]
    exact complete_large_all_default hc hyb k
  · rw [(islands_large_unique hc hy' hε' x).1 hx, islands_pbar]
    obtain ⟨a, i⟩ := p
    fin_cases a
    · simp only [islandVec]
      exact iff_of_true (complete_large_all_default hc hy' i) rfl
    · simp [islandVec, complete_pbar]

end Contagion

end Econ
