/-
# Shrouded attributes with partial education (Gabaix–Laibson, general `λ`)

Reference. X. Gabaix and D. Laibson (2006), "Shrouded Attributes, Consumer
Myopia, and Information Suppression in Competitive Markets", *QJE* 121(2),
§III (unshrouding educates a fraction `λ` of myopes) and Proposition 2.

`ShroudedAttributes.lean` treats GL's case `λ = 1` (unshrouding educates all
myopes). Here a firm that unshrouds educates only a share `λ ∈ [0, 1]` of the
myopes. Against rivals at the shrouded prices `(p*, v̂)`, a deviator offering
`(p, pa)` (`profitEducate`) then serves
* the remaining myopes `α(1 − λ)` iff `p ≤ p*`; they still look only at the
  base price and pay the add-on price `pa` (at most `v̂`);
* the sophisticates and the newly educated `1 − α + αλ` iff
  `p + min pa e ≤ p* + e`; they buy the add-on iff `pa ≤ e`.
At `λ = 1` this is `profitUnshrouded` and at `λ = 0` it is `profitShrouded`
(`profitEducate_one`, `profitEducate_zero`). Ties are resolved in the
deviator's favor, as in `ShroudedAttributes.lean`.

**Results** (`α, λ ∈ [0, 1]`).
* `profitEducate_nonpos` (curse of debiasing for every `λ`): if `ĉ ≤ e`
  (sophisticates' substitute is no cheaper than the firm's add-on cost; GL
  assume `ĉ < e < v̂`; together with the other hypotheses it also forces
  `ĉ ≤ v̂`, without which the claim fails) and `e − ĉ ≤ α(v̂ − ĉ)`, no deviation `(p, pa)` with `pa ≤ v̂`, shrouded or
  unshrouded with any education rate, earns positive profit.
* `profitEducate_pos`: if `α(v̂ − ĉ) < e − ĉ`, unshrouding at `(p*, e)` earns
  `e − ĉ − α(v̂ − ĉ) > 0` per consumer, whatever `λ`.
* `shrouded_equilibrium_iff`: with `ĉ ≤ e ≤ v̂`, the shrouded prices `(p*, v̂)`
  admit no profitable single-firm deviation (shrouded, or unshrouding with
  education rate `λ`) iff `e − ĉ ≤ α(v̂ − ĉ)`.
  The education rate `λ` does not enter the condition: any profit a deviator
  makes on the remaining myopes requires matching the loss-leader base price
  `p*`, and the educated consumers it then attracts are served at a loss.
* Non-vacuity: `example_market` satisfies the hypotheses of both directions
  for suitable `α`.

Modelling simplifications are those of `ShroudedAttributes.lean` (a deviator
that weakly undercuts captures the whole segment); the equilibrium is checked
against single-firm deviations only. Education is market-wide: the educated
consumers compare the deviator with rivals at `p* + e`. The deviator charges
one add-on price to all its customers, so the remaining myopes pay `pa` even
when it is below `v̂`. The profitable deviation `(p*, e)` in
`profitEducate_pos` ties the rivals' total price and so uses the tie-breaking
rule in the deviator's favor; with tie-sharing, undercutting `p*` slightly is
still profitable (not formalized).
-/
module

public import EconLean.Behavioral.ShroudedAttributes

@[expose] public section

namespace Econ.Shrouding

namespace Market

variable (M : Market)

/-- Per-consumer profit of a firm that offers `(p, pa)` and educates a share `λ`
of myopes, against rivals at `(p*, v̂)`. -/
noncomputable def profitEducate (lam p pa : ℝ) : ℝ :=
  (if p ≤ M.pStar then M.α * (1 - lam) * (p - M.c + (pa - M.cA)) else 0) +
    (if p + min pa M.e ≤ M.pStar + M.e then
      (1 - M.α + M.α * lam) * (p - M.c + if pa ≤ M.e then pa - M.cA else 0) else 0)

/-- Full education is the unshrouding deviation of `ShroudedAttributes.lean`. -/
theorem profitEducate_one (p pa : ℝ) : M.profitEducate 1 p pa = M.profitUnshrouded p pa := by
  unfold profitEducate profitUnshrouded
  split_ifs <;> ring

/-- No education is the shrouded deviation of `ShroudedAttributes.lean`. -/
theorem profitEducate_zero (p pa : ℝ) : M.profitEducate 0 p pa = M.profitShrouded p pa := by
  unfold profitEducate profitShrouded
  split_ifs <;> ring

/-- **Curse of debiasing for every education rate.** If `e − ĉ ≤ α(v̂ − ĉ)`,
no deviation with add-on price at most `v̂` earns positive profit, whatever the
share `λ ∈ [0, 1]` of myopes it educates. -/
theorem profitEducate_nonpos (hα0 : 0 ≤ M.α) (hα1 : M.α ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hce : M.cA ≤ M.e) (hcurse : M.e - M.cA ≤ M.α * (M.vA - M.cA)) {p pa : ℝ}
    (hpa : pa ≤ M.vA) : M.profitEducate lam p pa ≤ 0 := by
  unfold profitEducate
  have hps : M.pStar = M.c - M.α * (M.vA - M.cA) := rfl
  have hm : 0 ≤ M.α * (1 - lam) := mul_nonneg hα0 (by linarith)
  have hs : 0 ≤ 1 - M.α + M.α * lam := by nlinarith
  have hsum : M.α * (1 - lam) + (1 - M.α + M.α * lam) = 1 := by ring
  by_cases he : pa ≤ M.e
  · rw [min_eq_left he]
    simp only [he, ite_true]
    split_ifs with h1 h2 h2
    · -- both segments: total margin `p − c + pa − ĉ ≤ p* − c + e − ĉ ≤ 0`
      have : p - M.c + (pa - M.cA) ≤ 0 := by linarith
      nlinarith
    · have : p - M.c + (pa - M.cA) ≤ 0 := by nlinarith
      nlinarith
    · have : p - M.c + (pa - M.cA) ≤ 0 := by linarith
      nlinarith
    · simp
  · have he' : M.e < pa := lt_of_not_ge he
    rw [min_eq_right he'.le]
    simp only [he, ite_false, add_zero]
    split_ifs with h1 h2 h2
    · -- myopes pay `pa ≤ v̂`, the others substitute: total `≤ p − p* − αλ(v̂ − ĉ)`
      have hv : 0 ≤ M.vA - M.cA := by linarith
      have hmy : M.α * (1 - lam) * (p - M.c + (pa - M.cA)) ≤
          M.α * (1 - lam) * (p - M.c + (M.vA - M.cA)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      have : M.α * (1 - lam) * (p - M.c + (M.vA - M.cA)) +
          (1 - M.α + M.α * lam) * (p - M.c) = p - M.pStar - M.α * lam * (M.vA - M.cA) := by
        rw [hps]; ring
      nlinarith [mul_nonneg (mul_nonneg hα0 hl0) hv]
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · simp

/-- **When education pays, for every education rate.** If `α(v̂ − ĉ) < e − ĉ`,
unshrouding at `(p*, e)` earns `e − ĉ − α(v̂ − ĉ) > 0` per consumer. -/
theorem profitEducate_pos (lam : ℝ) (h : M.α * (M.vA - M.cA) < M.e - M.cA) :
    M.profitEducate lam M.pStar M.e = M.e - M.cA - M.α * (M.vA - M.cA) ∧
      0 < M.profitEducate lam M.pStar M.e := by
  have : M.profitEducate lam M.pStar M.e = M.e - M.cA - M.α * (M.vA - M.cA) := by
    unfold profitEducate pStar
    simp only [le_refl, ite_true, min_self]
    ring
  exact ⟨this, by rw [this]; linarith⟩

/-- **Shrouded equilibrium, any education rate** (GL Proposition 2): with
`α, λ ∈ [0, 1]` and `ĉ ≤ e ≤ v̂`, no single-firm deviation `(p, pa)` with
`pa ≤ v̂`, whether it keeps the add-on shrouded or unshrouds and educates a
share `λ` of myopes, is profitable against `(p*, v̂)` iff `e − ĉ ≤ α(v̂ − ĉ)`. -/
theorem shrouded_equilibrium_iff (hα0 : 0 ≤ M.α) (hα1 : M.α ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hce : M.cA ≤ M.e) (hev : M.e ≤ M.vA) :
    (∀ p pa, pa ≤ M.vA → M.profitShrouded p pa ≤ 0 ∧ M.profitEducate lam p pa ≤ 0) ↔
      M.e - M.cA ≤ M.α * (M.vA - M.cA) := by
  refine ⟨fun h => ?_, fun h p pa hpa => ⟨?_, M.profitEducate_nonpos hα0 hα1 hl0 hl1 hce h hpa⟩⟩
  · by_contra hlt
    push Not at hlt
    have := (M.profitEducate_pos lam hlt).2
    linarith [(h M.pStar M.e hev).2]
  · rw [← profitEducate_zero]
    exact M.profitEducate_nonpos hα0 hα1 le_rfl zero_le_one hce h hpa

/-- Non-vacuity: costs `c = 1`, `ĉ = 0`, substitution cost `e = 1`, `v̂ = 3`. -/
def example_market (a : ℝ) : Market := ⟨1, 0, 1, 3, a⟩

theorem example_shrouded :
    ∀ p pa, pa ≤ (example_market (1 / 2)).vA →
      (example_market (1 / 2)).profitShrouded p pa ≤ 0 ∧
        (example_market (1 / 2)).profitEducate (1 / 2) p pa ≤ 0 :=
  ((example_market (1 / 2)).shrouded_equilibrium_iff (lam := 1 / 2) (by norm_num [example_market])
    (by norm_num [example_market]) (by norm_num) (by norm_num) (by norm_num [example_market])
    (by norm_num [example_market])).2
    (by norm_num [example_market])

theorem example_unshrouded :
    0 < (example_market (1 / 4)).profitEducate (1 / 2) (example_market (1 / 4)).pStar
      (example_market (1 / 4)).e :=
  ((example_market (1 / 4)).profitEducate_pos (1 / 2) (by norm_num [example_market])).2

end Market

end Econ.Shrouding
