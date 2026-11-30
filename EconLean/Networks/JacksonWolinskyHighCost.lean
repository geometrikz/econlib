/-
# Jackson–Wolinsky: the empty network is efficient for high costs

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71, §3, Proposition 1(iii); M. O. Jackson (2008),
*Social and Economic Networks*, §6.3 (cited descriptively; result numbers not
checked against the text).

Same symmetric connections model as `JacksonWolinsky.lean`, with
`0 ≤ δ ≤ 1`. JW Proposition 1(iii): if `c > δ + (n − 2)δ²/2`, the empty
network is the unique efficient network.

**Method.** As in `JacksonWolinskyEfficiency.lean`, with `a = c + δ² − δ`
and `rᵢ` the number of other agents reachable from `i` (not its degree),
`value G ≤ ∑ᵢ (δ² rᵢ − 2a + 2a/(rᵢ + 1)) = ∑ᵢ rᵢ (δ² − 2a/(rᵢ + 1))`. When
`n δ² ≤ 2a` (i.e. `c ≥ δ + (n − 2)δ²/2`) each term is at most `0`, since
`rᵢ + 1 ≤ n`; when `n δ² < 2a` it is negative as soon as `rᵢ ≥ 1`.

**Results.**
* `value_le_bot`: if `c ≥ δ + (n − 2)δ²/2`, every network has value at most
  that of the empty network (`0`): the empty network is efficient.
* `value_lt_bot`: if `c > δ + (n − 2)δ²/2`, every nonempty network has
  strictly lower value than the empty network: it is the unique efficient
  network (JW Proposition 1(iii)).

At the boundary `c = δ + (n − 2)δ²/2` the star has value `0` too
(`value_star`), so there both are efficient.
-/
module

public import EconLean.Networks.JacksonWolinskyEfficiency

@[expose] public section

noncomputable section

namespace Econ

namespace JacksonWolinsky

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- For high costs each agent's term `δ² r − 2a + 2a/(r + 1)` is nonpositive. -/
theorem term_nonpos {δ a r N : ℝ} (hr0 : 0 ≤ r) (hrN : r ≤ N - 1) (hb : N * δ ^ 2 ≤ 2 * a) :
    δ ^ 2 * r - 2 * a + 2 * a / (r + 1) ≤ 0 := by
  have e : δ ^ 2 * r - 2 * a + 2 * a / (r + 1) = r * (δ ^ 2 - 2 * a / (r + 1)) := by
    field_simp; ring
  have hq : δ ^ 2 ≤ 2 * a / (r + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg δ]
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)

theorem term_neg {δ a r N : ℝ} (hr0 : 0 < r) (hrN : r ≤ N - 1) (hb : N * δ ^ 2 < 2 * a) :
    δ ^ 2 * r - 2 * a + 2 * a / (r + 1) < 0 := by
  have e : δ ^ 2 * r - 2 * a + 2 * a / (r + 1) = r * (δ ^ 2 - 2 * a / (r + 1)) := by
    field_simp; ring
  have hq : δ ^ 2 < 2 * a / (r + 1) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg δ]
  rw [e]
  exact mul_neg_of_pos_of_neg hr0 (by linarith)

theorem reachCount_le_real (i : Fin n) : (reachCount G i : ℝ) ≤ n - 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have : ((reachCount G i : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast reachCount_le G i
  rw [Nat.cast_sub (by exact_mod_cast hn)] at this
  simpa using this

/-- The value of a network is at most the sum of the agent terms. -/
theorem value_le_terms {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h1 : δ - δ ^ 2 ≤ c) :
    value G δ c ≤ ∑ i, (δ ^ 2 * (reachCount G i : ℝ) - 2 * (c + δ ^ 2 - δ) +
      2 * (c + δ ^ 2 - δ) / ((reachCount G i : ℝ) + 1)) := by
  rw [← bound_eq]
  have hE : ((univ.filter fun i => root G i ≠ i).card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_nonroots_le G
  have A := value_le_links G (c := c) hδ0 hδ1
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 2 * (c + δ ^ 2 - δ))
  linarith

/-- **JW Proposition 1(iii), efficiency**: if `c ≥ δ + (n − 2)δ²/2`, no network
has higher value than the empty network. -/
theorem value_le_bot {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ + ((n : ℝ) - 2) * δ ^ 2 / 2 ≤ c) :
    value G δ c ≤ value (⊥ : SimpleGraph (Fin n)) δ c := by
  rw [value_bot]
  have h1 : δ - δ ^ 2 ≤ c := by nlinarith [sq_nonneg δ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (value_le_terms G hδ0 hδ1 h1).trans ?_
  refine sum_nonpos fun i _ => term_nonpos (N := n) (Nat.cast_nonneg _)
    (reachCount_le_real G i) (by linarith)

/-- **JW Proposition 1(iii), uniqueness**: if `c > δ + (n − 2)δ²/2`, every
nonempty network has strictly lower value than the empty network. -/
theorem value_lt_bot {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ + ((n : ℝ) - 2) * δ ^ 2 / 2 < c) (hG : G ≠ ⊥) :
    value G δ c < value (⊥ : SimpleGraph (Fin n)) δ c := by
  rw [value_bot]
  have h1 : δ - δ ^ 2 ≤ c := by nlinarith [sq_nonneg δ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨i, j, hij⟩ : ∃ i j, G.Adj i j := by
    by_contra hne
    push Not at hne
    exact hG (by ext a b; simpa using hne a b)
  have hri : (0 : ℝ) < reachCount G i := by
    have : 0 < reachCount G i := card_pos.2
      ⟨j, mem_filter.2 ⟨mem_erase.2 ⟨hij.ne.symm, mem_univ _⟩, hij.reachable⟩⟩
    exact_mod_cast this
  refine (value_le_terms G hδ0 hδ1 h1).trans_lt ?_
  refine sum_neg' (fun k _ => term_nonpos (N := n) (Nat.cast_nonneg _)
    (reachCount_le_real G k) (by linarith)) ⟨i, mem_univ _, ?_⟩
  exact term_neg (N := n) hri (reachCount_le_real G i) (by linarith)

end JacksonWolinsky

end Econ
