/-
# Markups in production networks: cost-based Domar weights (Baqaee–Farhi)

Baqaee–Farhi (2020), "Productivity and Misallocation in General Equilibrium",
QJE 135(1), §3–4 (cost-based Domar weights `λ̃ = b'(I − Ω̃)⁻¹`);
Carvalho–Tahbaz-Salehi (2019), §2–3; Hulten (1978).

`Macro/ProductionNetworks` proves Hulten's theorem for a competitive
Cobb–Douglas network: the elasticity of real GDP to sector `i`'s productivity
is its Domar weight (sales over GDP). `Bridges/Networks/Markups` treated two
examples: a horizontal economy (no intermediates, where sales and cost
weights coincide) and a vertical chain where sales weights fail and cost
weights work. This
file proves it for **every** Cobb–Douglas network with sector-specific
markups.

**The economy.** As in `ProductionNetworks` (`Network`: cost shares `Ω`,
labour shares `αᵢ = 1 − Σⱼ ωᵢⱼ > 0`, household shares `β`, one unit of
labour, wage `1`), but sector `i` charges a markup `μᵢ ≥ 1` over marginal
cost.
* **Prices** (`IsMarkupPrice`): `πᵢ = log μᵢ − log zᵢ + kᵢ + Σⱼ ωᵢⱼ πⱼ`. The
  cost shares `ωᵢⱼ` are still the Cobb–Douglas exponents.
* **Revenue-based input–output matrix**: sector `i` spends `ωᵢⱼ/μᵢ` of its
  *revenue* on input `j` (`withMarkups`). Its Leontief inverse gives the
  **revenue-based** (sales) Domar weights `revDomar = β'(I − Ω/μ)⁻¹`.
* **Equilibrium** (`IsMarkupEq`): sales `Sᵢ` and nominal GDP `E` clear goods
  markets, `Sᵢ = βᵢ E + Σⱼ (ωⱼᵢ/μⱼ) Sⱼ`, and the labour market,
  `Σᵢ αᵢ Sᵢ/μᵢ = 1`. Real GDP is `log Y = log E − log CPI` (`logY`).

**Results.**
* `existsUnique_markupPrice`, `markupEq_iff`, `existsUnique_markupEq`: prices
  and the equilibrium are unique; `S = E · revDomar`, `E = 1/laborShare` where
  `laborShare = Σᵢ αᵢ revDomarᵢ/μᵢ > 0` is labour's share of GDP.
  (`IsMarkupEq` does not involve productivity, so neither does the
  equilibrium.) `income_eq`: nominal GDP is wages plus profits,
  `E = 1 + Σᵢ (1 − 1/μᵢ) Sᵢ`; `laborShare_le_one`.
* `hulten_cost_based`: with fixed markups, for any two productivity vectors,
  `log Y(z') − log Y(z) = Σᵢ λ̃ᵢ (log z'ᵢ − log zᵢ)` where
  `λ̃ = β'(I − Ω)⁻¹` is the **cost-based** Domar weight (`domar` of the
  cost-share network), Baqaee–Farhi's Theorem 1 with Cobb–Douglas and fixed
  markups.
* `logY_change`: the exact global form of Baqaee–Farhi's Theorem 1 with
  Cobb–Douglas when markups change too:
  `Δ log Y = Σᵢ λ̃ᵢ (Δ log zᵢ − Δ log μᵢ) − Δ log laborShare`.
* `salesShare_eq`: sales over GDP are the revenue-based weights `revDomar`.
* `revDomar_le_domar`, `revDomar_lt_domar`: with markups `≥ 1`, sales weights
  are at most the cost weights, strictly so for a sector that sells to a
  sector with a markup above one whose cost weight is positive. So
  sales-weighted Hulten (`hulten_sales_fails`) understates the magnitude of
  the GDP response.
* `vertical`: the vertical economy of `Bridges/Networks/Markups` as a network:
  cost weight `ω`, sales weight `ω/μ`, labour share `1/μ`.
* `revDomar_one`: without markups the two weights coincide (Hulten).

**Scope.** Cobb–Douglas technologies and preferences and one primary factor.
The Hulten-type results (`hulten_cost_based`, `hulten_sales_fails`) hold
markups fixed, so Baqaee–Farhi's allocative-efficiency term vanishes;
`logY_change` lets markups change and shows that term as the change in log
labour share. Prices are the markup-over-unit-cost
conditions and the equilibrium is defined by market-clearing identities, as
in `ProductionNetworks`.
-/
module

public import EconLean.Macro.ProductionNetworks
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section

namespace Econ
namespace ProdNetworks
namespace Network

open Matrix Finset Real

variable {n : Type*} [Fintype n] [DecidableEq n] (N : Network n)

/-- The **revenue-based** network: sector `i` spends the share `ωᵢⱼ/μᵢ` of its
revenue on input `j` when it charges the markup `μᵢ ≥ 1`. -/
def withMarkups (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : Network n where
  Ω i j := N.Ω i j / μ i
  β := N.β
  hΩ i j := div_nonneg (N.hΩ i j) (by linarith [hμ i])
  hrow i := by
    rw [← sum_div]
    have h0 : 0 ≤ ∑ j, N.Ω i j := sum_nonneg fun j _ => N.hΩ i j
    exact lt_of_le_of_lt (div_le_self h0 (hμ i)) (N.hrow i)
  hβ := N.hβ
  sum_β := N.sum_β

/-- **Revenue-based (sales) Domar weights** `β'(I − Ω/μ)⁻¹`. -/
def revDomar (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : n → ℝ := (N.withMarkups μ hμ).domar

/-- **Labour's share of GDP** `Σᵢ αᵢ revDomarᵢ/μᵢ`. -/
def laborShare (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : ℝ :=
  ∑ i, N.α i * N.revDomar μ hμ i / μ i

/-- Log prices under markups: price is markup times unit cost. -/
def IsMarkupPrice (μ z π : n → ℝ) : Prop :=
  ∀ i, π i = log (μ i) - log (z i) + N.k i + ∑ j, N.Ω i j * π j

/-- Equilibrium sales `S` and nominal GDP `E` (wage `1`): goods-market and
labour-market clearing. Sector `i`'s cost is `Sᵢ/μᵢ`, of which it spends the
share `αᵢ` on labour and `ωᵢⱼ` on good `j`. -/
structure IsMarkupEq (μ : n → ℝ) (S : n → ℝ) (E : ℝ) : Prop where
  goods : ∀ i, S i = N.β i * E + ∑ j, N.Ω j i / μ j * S j
  labor : ∑ i, N.α i * S i / μ i = 1

/-- Log real GDP: nominal GDP over the consumer price index. -/
def logY (π : n → ℝ) (E : ℝ) : ℝ := N.logGDP π + log E

omit [DecidableEq n] in
theorem withMarkups_Ω (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i j : n) :
    (N.withMarkups μ hμ).Ω i j = N.Ω i j / μ i := rfl

/-! ### Prices -/

omit [DecidableEq n] in
theorem isMarkupPrice_iff {μ z π : n → ℝ} (hz : ∀ i, 0 < z i) (hμ : ∀ i, 0 < μ i) :
    N.IsMarkupPrice μ z π ↔ N.IsPriceSystem (fun i => z i / μ i) π := by
  refine forall_congr' fun i => ?_
  rw [log_div (hz i).ne' (hμ i).ne']
  constructor <;> intro h <;> linarith

/-- **Existence and uniqueness of prices under markups.** -/
theorem existsUnique_markupPrice {μ z : n → ℝ} (hz : ∀ i, 0 < z i) (hμ : ∀ i, 0 < μ i) :
    ∃! π, N.IsMarkupPrice μ z π := by
  obtain ⟨π, hπ, hu⟩ := N.existsUnique_price fun i => z i / μ i
  exact ⟨π, (N.isMarkupPrice_iff hz hμ).2 hπ,
    fun π' h => hu π' ((N.isMarkupPrice_iff hz hμ).1 h)⟩

/-! ### Sales and nominal GDP -/

omit [DecidableEq n] in
/-- A supersolution of the sales equations with non-negative final demand is
non-negative (as `nonneg_of_isSales`, with any `f ≥ 0` in place of `β`). -/
theorem nonneg_of_eq_add (M : Network n) {S f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hS : ∀ i, S i = f i + ∑ j, M.Ω j i * S j) (i : n) : 0 ≤ S i := by
  set w : n → ℝ := fun i => min (S i) 0 with hw
  have hw0 : ∀ i, w i ≤ 0 := fun i => min_le_right _ _
  have hge : ∀ i, ∑ j, M.Ω j i * w j ≤ w i := by
    intro i
    have h1 : ∑ j, M.Ω j i * w j ≤ ∑ j, M.Ω j i * S j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (M.hΩ _ _)
    have h2 : ∑ j, M.Ω j i * w j ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (M.hΩ _ _) (hw0 j)
    have h3 := hS i
    have h4 := hf i
    simp only [hw, le_min_iff]
    exact ⟨by linarith, h2⟩
  have hsum : ∑ j, w j * (1 - ∑ i, M.Ω j i) ≥ 0 := by
    have : ∑ i, ∑ j, M.Ω j i * w j ≤ ∑ i, w i := sum_le_sum fun i _ => hge i
    rw [sum_comm] at this
    simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum]
    have e : ∑ y, ∑ x, w y * M.Ω y x = ∑ y, ∑ x, M.Ω y x * w y :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]; linarith
  have hterm : ∀ j, w j * (1 - ∑ i, M.Ω j i) ≤ 0 := fun j =>
    mul_nonpos_of_nonpos_of_nonneg (hw0 j) (by linarith [M.hrow j])
  have hz : w i * (1 - ∑ k, M.Ω i k) = 0 :=
    (sum_eq_zero_iff_of_nonpos fun j _ => hterm j).1
      (le_antisymm (sum_nonpos fun j _ => hterm j) hsum) i (mem_univ _)
  have hpos : 0 < 1 - ∑ k, M.Ω i k := by linarith [M.hrow i]
  have : w i = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · linarith
  have : min (S i) 0 = 0 := this
  rw [min_eq_right_iff] at this
  exact this

theorem revDomar_nonneg (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i : n) : 0 ≤ N.revDomar μ hμ i :=
  (N.withMarkups μ hμ).domar_nonneg i

/-- Labour's share of GDP is positive. -/
theorem laborShare_pos (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : 0 < N.laborShare μ hμ := by
  set M := N.withMarkups μ hμ
  have h1 := M.sum_domar_mul_α
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < M.domar i * M.α i := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    linarith
  have hαM : 0 < M.α i := by
    show 0 < 1 - ∑ j, M.Ω i j
    linarith [M.hrow i]
  have hd : 0 < M.domar i := pos_of_mul_pos_left hi hαM.le
  have hα : 0 < N.α i := by show 0 < 1 - ∑ j, N.Ω i j; linarith [N.hrow i]
  have hμ0 : ∀ j, 0 < μ j := fun j => by linarith [hμ j]
  have hterm : ∀ j, 0 ≤ N.α j * N.revDomar μ hμ j / μ j := fun j => by
    have : 0 < N.α j := by show 0 < 1 - ∑ k, N.Ω j k; linarith [N.hrow j]
    exact div_nonneg (mul_nonneg this.le (N.revDomar_nonneg μ hμ j)) (hμ0 j).le
  calc 0 < N.α i * N.revDomar μ hμ i / μ i := div_pos (mul_pos hα hd) (hμ0 i)
    _ ≤ N.laborShare μ hμ := single_le_sum (fun j _ => hterm j) (mem_univ i)

/-- **The equilibrium with markups**: goods and labour markets clear iff sales
are nominal GDP times the revenue-based Domar weights and nominal GDP is the
inverse of labour's share. -/
theorem markupEq_iff (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (S : n → ℝ) (E : ℝ) :
    N.IsMarkupEq μ S E ↔
      (S = fun i => E * N.revDomar μ hμ i) ∧ E = 1 / N.laborShare μ hμ := by
  set M := N.withMarkups μ hμ
  have hR := M.isSales_domar
  have hgoods : (∀ i, S i = N.β i * E + ∑ j, N.Ω j i / μ j * S j) ↔
      S = fun i => E * N.revDomar μ hμ i := by
    constructor
    · intro h
      set T : n → ℝ := fun i => S i + (1 - E) * M.domar i
      have hT : M.IsSales T := fun i => by
        have h' : S i = N.β i * E + ∑ j, M.Ω j i * S j := h i
        have hR' : M.domar i = N.β i + ∑ j, M.Ω j i * M.domar j := hR i
        have hs : ∑ j, M.Ω j i * T j =
            ∑ j, M.Ω j i * S j + (1 - E) * ∑ j, M.Ω j i * M.domar j := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by simp only [T]; ring
        show T i = N.β i + ∑ j, M.Ω j i * T j
        rw [hs]
        simp only [T]
        linear_combination h' + (1 - E) * hR'
      have := (M.isSales_iff T).1 hT
      funext i
      have hi := congrFun this i
      simp only [T] at hi
      show S i = E * M.domar i
      linarith
    · rintro rfl i
      have hR' : M.domar i = N.β i + ∑ j, M.Ω j i * M.domar j := hR i
      have hs : ∑ j, N.Ω j i / μ j * (E * N.revDomar μ hμ j) =
          E * ∑ j, M.Ω j i * M.domar j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by
          show N.Ω _ i / μ _ * (E * M.domar _) = E * (N.Ω _ i / μ _ * M.domar _)
          ring
      show E * M.domar i = N.β i * E + ∑ j, N.Ω j i / μ j * (E * N.revDomar μ hμ j)
      rw [hs]
      linear_combination E * hR'
  constructor
  · intro h
    have hS := hgoods.1 h.goods
    refine ⟨hS, ?_⟩
    have hl := h.labor
    rw [hS] at hl
    have e : ∑ i, N.α i * (E * N.revDomar μ hμ i) / μ i = E * N.laborShare μ hμ := by
      rw [laborShare, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e] at hl
    rw [eq_div_iff (N.laborShare_pos μ hμ).ne']
    exact hl
  · rintro ⟨hS, hE⟩
    refine ⟨hgoods.2 hS, ?_⟩
    rw [hS]
    have e : ∑ i, N.α i * (E * N.revDomar μ hμ i) / μ i = E * N.laborShare μ hμ := by
      rw [laborShare, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e, hE, one_div, inv_mul_cancel₀ (N.laborShare_pos μ hμ).ne']

/-- **Existence and uniqueness of the equilibrium with markups.** -/
theorem existsUnique_markupEq (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) :
    ∃! p : (n → ℝ) × ℝ, N.IsMarkupEq μ p.1 p.2 := by
  refine ⟨((fun i => 1 / N.laborShare μ hμ * N.revDomar μ hμ i), 1 / N.laborShare μ hμ),
    (N.markupEq_iff μ hμ _ _).2 ⟨rfl, rfl⟩, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := (N.markupEq_iff μ hμ _ _).1 hp
  ext1
  · rw [h1, h2]
  · exact h2

/-- **Sales shares are the revenue-based Domar weights.** -/
theorem salesShare_eq {μ : n → ℝ} (hμ : ∀ i, 1 ≤ μ i) {S : n → ℝ} {E : ℝ}
    (h : N.IsMarkupEq μ S E) (i : n) : S i / E = N.revDomar μ hμ i := by
  obtain ⟨hS, hE⟩ := (N.markupEq_iff μ hμ S E).1 h
  have hE0 : E ≠ 0 := by
    rw [hE]; exact one_div_ne_zero (N.laborShare_pos μ hμ).ne'
  rw [hS]
  field_simp


omit [DecidableEq n] in
/-- **Income equals expenditure**: nominal GDP is the wage bill (`1`) plus
profits `Σᵢ (1 − 1/μᵢ) Sᵢ`. -/
theorem income_eq {μ S : n → ℝ} {E : ℝ} (hμ : ∀ i, 1 ≤ μ i) (h : N.IsMarkupEq μ S E) :
    E = 1 + ∑ i, (1 - 1 / μ i) * S i := by
  have hμ0 : ∀ i, μ i ≠ 0 := fun i => by linarith [hμ i]
  have hs : ∑ i, S i = E + ∑ j, (1 - N.α j) / μ j * S j := by
    have : ∑ i, S i = ∑ i, (N.β i * E + ∑ j, N.Ω j i / μ j * S j) :=
      sum_congr rfl fun i _ => h.goods i
    rw [this, sum_add_distrib, ← sum_mul, N.sum_β, one_mul, sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_div]
    show (∑ i, N.Ω j i) / μ j * S j = (1 - (1 - ∑ i, N.Ω j i)) / μ j * S j
    ring_nf
  have hl := h.labor
  have e : ∑ i, (1 - 1 / μ i) * S i = ∑ i, S i - ∑ j, (1 - N.α j) / μ j * S j -
      ∑ i, N.α i * S i / μ i := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by field_simp; ring
  rw [e, hs, hl]
  ring

/-- Labour's share of GDP is at most one (profits are non-negative). -/
theorem laborShare_le_one (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) : N.laborShare μ hμ ≤ 1 := by
  have hpos := N.laborShare_pos μ hμ
  set E := 1 / N.laborShare μ hμ
  have h := (N.markupEq_iff μ hμ (fun i => E * N.revDomar μ hμ i) E).2 ⟨rfl, rfl⟩
  have hE := N.income_eq hμ h
  have hprof : 0 ≤ ∑ i, (1 - 1 / μ i) * (E * N.revDomar μ hμ i) := sum_nonneg fun i _ => by
    have hμi : 0 < μ i := by linarith [hμ i]
    have : 1 / μ i ≤ 1 := by rw [div_le_one hμi]; exact hμ i
    exact mul_nonneg (by linarith) (mul_nonneg (by positivity) (N.revDomar_nonneg μ hμ i))
  have : 1 ≤ E := by rw [hE]; linarith
  rw [show E = 1 / N.laborShare μ hμ from rfl, le_div_iff₀ hpos] at this
  linarith

/-- **Baqaee–Farhi with changing markups (Cobb–Douglas, global form)**: for
markups `μ, μ' ≥ 1`, productivities `z, z'` and their equilibria,
`Δ log Y = Σᵢ λ̃ᵢ (Δ log zᵢ − Δ log μᵢ) − Δ log laborShare`. -/
theorem logY_change {μ μ' z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hμ' : ∀ i, 1 ≤ μ' i) (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ' z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ' S' E') :
    N.logY π' E' - N.logY π E =
      ∑ i, N.domar i * ((log (z' i) - log (μ' i)) - (log (z i) - log (μ i))) -
        (log (N.laborShare μ' hμ') - log (N.laborShare μ hμ)) := by
  have hμ0 : ∀ i, 0 < μ i := fun i => by linarith [hμ i]
  have hμ0' : ∀ i, 0 < μ' i := fun i => by linarith [hμ' i]
  have hh := N.hulten (fun i => div_pos (hz i) (hμ0 i)) (fun i => div_pos (hz' i) (hμ0' i))
    ((N.isMarkupPrice_iff hz hμ0).1 hπ) ((N.isMarkupPrice_iff hz' hμ0').1 hπ')
  have hE := ((N.markupEq_iff μ hμ S E).1 h).2
  have hE' := ((N.markupEq_iff μ' hμ' S' E').1 h').2
  rw [logY, logY, hE, hE', one_div, one_div, log_inv, log_inv]
  have e : ∑ i, N.domar i * (log (z' i / μ' i) - log (z i / μ i)) =
      ∑ i, N.domar i * ((log (z' i) - log (μ' i)) - (log (z i) - log (μ i))) :=
    sum_congr rfl fun i _ => by
      rw [log_div (hz' i).ne' (hμ0' i).ne', log_div (hz i).ne' (hμ0 i).ne']
  rw [← e, ← hh]
  ring

/-! ### Hulten with markups -/

/-- **Hulten's theorem with markups (cost-based Domar weights).** With markups
`μ ≥ 1` held fixed, for any two productivity vectors and their equilibria,
the change in log real GDP is the sum of the changes in log productivity
weighted by the **cost-based** Domar weights `β'(I − Ω)⁻¹`, not by the sales
weights. -/
theorem hulten_cost_based {μ z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ S' E') :
    N.logY π' E' - N.logY π E = ∑ i, N.domar i * (log (z' i) - log (z i)) := by
  have hμ0 : ∀ i, 0 < μ i := fun i => by linarith [hμ i]
  have hEE : E' = E := by
    rw [((N.markupEq_iff μ hμ S E).1 h).2, ((N.markupEq_iff μ hμ S' E').1 h').2]
  have hh := N.hulten (fun i => div_pos (hz i) (hμ0 i)) (fun i => div_pos (hz' i) (hμ0 i))
    ((N.isMarkupPrice_iff hz hμ0).1 hπ) ((N.isMarkupPrice_iff hz' hμ0).1 hπ')
  rw [logY, logY, hEE, show ∀ a b c : ℝ, a + c - (b + c) = a - b from fun _ _ _ => by ring, hh]
  refine sum_congr rfl fun i _ => ?_
  rw [log_div (hz' i).ne' (hμ0 i).ne', log_div (hz i).ne' (hμ0 i).ne']
  ring

/-! ### Sales weights versus cost weights -/

/-- **Sales weights are at most cost weights** when markups are at least one. -/
theorem revDomar_le_domar (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) (i : n) :
    N.revDomar μ hμ i ≤ N.domar i := by
  set M := N.withMarkups μ hμ
  have hD := N.isSales_domar
  have hR := M.isSales_domar
  set f : n → ℝ := fun i => ∑ j, (N.Ω j i - N.Ω j i / μ j) * N.domar j
  have hf : ∀ i, 0 ≤ f i := fun i => sum_nonneg fun j _ => by
    have hμj : 0 < μ j := by linarith [hμ j]
    have : N.Ω j i / μ j ≤ N.Ω j i := div_le_self (N.hΩ j i) (hμ j)
    exact mul_nonneg (by linarith) (N.domar_nonneg j)
  have hw : ∀ i, N.domar i - M.domar i = f i + ∑ j, M.Ω j i * (N.domar j - M.domar j) :=
    fun i => by
      rw [hD i, hR i]
      show N.β i + ∑ j, N.Ω j i * N.domar j - (N.β i + ∑ j, N.Ω j i / μ j * M.domar j) =
        ∑ j, (N.Ω j i - N.Ω j i / μ j) * N.domar j +
          ∑ j, N.Ω j i / μ j * (N.domar j - M.domar j)
      rw [← sum_add_distrib, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
  have := nonneg_of_eq_add M hf hw i
  show M.domar i ≤ N.domar i
  linarith

/-- **Strictly so for a supplier of a marked-up sector**: if sector `i` sells
to a sector `j` with markup `μⱼ > 1` and the buyer `j` has positive
cost-based Domar weight,
then `i`'s sales weight is strictly below its cost weight. -/
theorem revDomar_lt_domar (μ : n → ℝ) (hμ : ∀ i, 1 ≤ μ i) {i j : n} (hμj : 1 < μ j)
    (hΩ : 0 < N.Ω j i) (hd : 0 < N.domar j) : N.revDomar μ hμ i < N.domar i := by
  set M := N.withMarkups μ hμ
  have hD := N.isSales_domar
  have hR := M.isSales_domar
  have hw0 : ∀ k, 0 ≤ N.domar k - M.domar k := fun k => by
    have := N.revDomar_le_domar μ hμ k
    show 0 ≤ N.domar k - N.revDomar μ hμ k
    linarith
  have hμ0 : ∀ k, 0 < μ k := fun k => by linarith [hμ k]
  have e : N.domar i - M.domar i = ∑ k, (N.Ω k i - N.Ω k i / μ k) * N.domar k +
      ∑ k, N.Ω k i / μ k * (N.domar k - M.domar k) := by
    rw [hD i, hR i]
    show N.β i + ∑ k, N.Ω k i * N.domar k - (N.β i + ∑ k, N.Ω k i / μ k * M.domar k) = _
    rw [← sum_add_distrib, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hterm : ∀ k, 0 ≤ (N.Ω k i - N.Ω k i / μ k) * N.domar k := fun k => by
    have : N.Ω k i / μ k ≤ N.Ω k i := div_le_self (N.hΩ k i) (hμ k)
    exact mul_nonneg (by linarith) (N.domar_nonneg k)
  have hj : 0 < (N.Ω j i - N.Ω j i / μ j) * N.domar j := by
    refine mul_pos ?_ hd
    have : N.Ω j i / μ j < N.Ω j i := div_lt_self hΩ hμj
    linarith
  have h1 : (N.Ω j i - N.Ω j i / μ j) * N.domar j ≤
      ∑ k, (N.Ω k i - N.Ω k i / μ k) * N.domar k :=
    single_le_sum (fun k _ => hterm k) (mem_univ j)
  have h2 : 0 ≤ ∑ k, N.Ω k i / μ k * (N.domar k - M.domar k) :=
    sum_nonneg fun k _ => mul_nonneg (div_nonneg (N.hΩ k i) (hμ0 k).le) (hw0 k)
  show M.domar i < N.domar i
  linarith

/-- **Sales-weighted Hulten fails**: when only sector `i`'s productivity
changes, the change in log real GDP is `λ̃ᵢ Δ log zᵢ`, which differs from the
sales-weighted prediction `revDomarᵢ Δ log zᵢ` whenever the two weights
differ and productivity changes. -/
theorem hulten_sales_fails {μ z z' π π' S S' : n → ℝ} {E E' : ℝ} (hμ : ∀ i, 1 ≤ μ i)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i) {i : n} (hzi : ∀ j, j ≠ i → z' j = z j)
    (hπ : N.IsMarkupPrice μ z π) (hπ' : N.IsMarkupPrice μ z' π')
    (h : N.IsMarkupEq μ S E) (h' : N.IsMarkupEq μ S' E') :
    N.logY π' E' - N.logY π E = N.domar i * (log (z' i) - log (z i)) ∧
      (N.revDomar μ hμ i ≠ N.domar i → z' i ≠ z i →
        N.logY π' E' - N.logY π E ≠ N.revDomar μ hμ i * (log (z' i) - log (z i))) := by
  have e : N.logY π' E' - N.logY π E = N.domar i * (log (z' i) - log (z i)) := by
    rw [N.hulten_cost_based hμ hz hz' hπ hπ' h h']
    rw [sum_eq_single i (fun j _ hj => by rw [hzi j hj, sub_self, mul_zero])
      (fun h => absurd (mem_univ i) h)]
  refine ⟨e, fun hne hz'z heq => ?_⟩
  rw [e] at heq
  have hl : log (z' i) - log (z i) ≠ 0 := by
    intro h0
    exact hz'z (log_injOn_pos (hz' i) (hz i) (by linarith))
  exact hne (mul_right_cancel₀ hl heq).symm

/-- **Without markups the weights coincide** (Hulten): `revDomar 1 = domar`. -/
theorem revDomar_one : N.revDomar (fun _ => 1) (fun _ => le_rfl) = N.domar := by
  have : N.withMarkups (fun _ => 1) (fun _ => le_rfl) = N := by
    cases N
    simp only [withMarkups, div_one]
  rw [revDomar, this]

/-! ### Example: the vertical economy -/

/-- The network analogue of the **vertical economy** of
`Bridges/Networks/Markups` (`Bridges/Networks/MarkupNetworkLink` proves that
its equilibrium real GDP and weights are the hand-built ones):
sector `0` uses only labour, sector `1` uses input `0` with cost share `ω` and
labour, and the household buys only good `1`. -/
def vertical (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) : Network (Fin 2) where
  Ω i j := if i = 1 ∧ j = 0 then ω else 0
  β i := if i = 1 then 1 else 0
  hΩ i j := by split_ifs <;> linarith
  hrow i := by fin_cases i <;> simp [hω1]
  hβ i := by split_ifs <;> norm_num
  sum_β := by simp

/-- Markup `μ` downstream (sector `1`) only. -/
def verticalMarkup (μ : ℝ) : Fin 2 → ℝ := fun i => if i = 1 then μ else 1

theorem one_le_verticalMarkup {μ : ℝ} (hμ1 : 1 ≤ μ) (i : Fin 2) : 1 ≤ verticalMarkup μ i := by
  unfold verticalMarkup; split_ifs <;> linarith

/-- In the vertical economy with markup `μ` downstream only, the upstream
sector's cost weight is `ω`, its sales weight is `ω/μ` (strictly smaller when
`ω > 0` and `μ > 1`), and labour's share of GDP is `1/μ`. -/
theorem vertical_weights (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) (μ : ℝ) (hμ1 : 1 ≤ μ) :
    (vertical ω hω0 hω1).domar 0 = ω ∧ (vertical ω hω0 hω1).domar 1 = 1 ∧
      (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 0 = ω / μ ∧
      (vertical ω hω0 hω1).revDomar (verticalMarkup μ) (one_le_verticalMarkup hμ1) 1 = 1 ∧
      (vertical ω hω0 hω1).laborShare (verticalMarkup μ) (one_le_verticalMarkup hμ1) = 1 / μ ∧
      (0 < ω → 1 < μ → (vertical ω hω0 hω1).revDomar (verticalMarkup μ)
        (one_le_verticalMarkup hμ1) 0 < (vertical ω hω0 hω1).domar 0) := by
  set N := vertical ω hω0 hω1
  set m := verticalMarkup μ with hm_def
  set hm := one_le_verticalMarkup hμ1
  have hm1 : m 1 = μ := by simp [hm_def, verticalMarkup]
  have hv1 : verticalMarkup μ 1 = μ := by simp [verticalMarkup]
  have hv0 : verticalMarkup μ 0 = 1 := by simp [verticalMarkup]
  have hμ0 : 0 < μ := by linarith
  have hD : N.domar = ![ω, 1] := by
    refine ((N.isSales_iff _).1 fun i => ?_).symm
    fin_cases i <;> simp [N, vertical]
  have hR : N.revDomar m hm = ![ω / μ, 1] := by
    refine (((N.withMarkups m hm).isSales_iff _).1 fun i => ?_).symm
    fin_cases i <;> simp [N, hm1, vertical, withMarkups, Fin.sum_univ_two]
  have hDi : ∀ i, N.domar i = ![ω, 1] i := fun i => by rw [hD]
  have hRi : ∀ i, N.revDomar m hm i = ![ω / μ, 1] i := fun i => by rw [hR]
  refine ⟨by simpa using hDi 0, by simpa using hDi 1, by simpa using hRi 0,
    by simpa using hRi 1, ?_, fun hω hμ => ?_⟩
  · rw [laborShare, Fin.sum_univ_two, hRi, hRi]
    simp only [α, N, vertical, Fin.sum_univ_two]
    norm_num
    rw [hv0, hv1]
    field_simp
    ring
  · rw [hRi, hDi]
    simp only [Matrix.cons_val_zero]
    exact div_lt_self hω hμ

end Network
end ProdNetworks
end Econ
