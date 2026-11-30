/-
# Spatial equilibrium with agglomeration and congestion (reduced form)

Redding and Rossi-Hansberg (2017), "Quantitative Spatial Economics", ARE,
§3 (reduced-form welfare); Allen and Arkolakis (2014), "Trade and the
Topography of the Spatial Economy", QJE (this is the homogeneous-good,
`σ → ∞`, limit of their model without trade costs); Krugman (1991) on
multiplicity under agglomeration.

**Setting.** Finitely many locations `i` with fundamentals `A i > 0` and a
fixed total population `L̄ > 0`. Welfare in a location with population `L`
is `A i L^{−γ}`, where `γ = β − α` is congestion (`β`, e.g. housing) net of
agglomeration (`α`, productivity spillovers). A **spatial equilibrium**
(`IsEq`) is a population distribution `L ≥ 0` summing to `L̄` and a welfare
level `W` such that every occupied location yields `W` and no worker gains by
moving to an empty location: arbitrarily small entering populations get at
most `W` (`∀ᶠ ε in 𝓝[>] 0, A i ε^{−γ} ≤ W`).

**Results.**
* `interior_eq`, `interior_unique`: for any `γ ≠ 0` there is exactly one
  equilibrium with every location occupied,
  `L i = L̄ A i^{1/γ} / Σ_j A j^{1/γ}` (`Lstar`), with welfare
  `W = (L̄ / Σ_j A j^{1/γ})^{−γ}`. For `γ < 0` this interior equilibrium
  ranks locations perversely (better fundamentals, fewer people) and is the
  unstable one; its stability is not formalized.
* `congestion_occupied`, `congestion_unique`: if congestion strictly
  dominates (`γ > 0`), every location is occupied in every equilibrium, so
  the equilibrium is **unique**. (In Allen–Arkolakis with Armington goods and
  no trade costs the effective congestion also includes the dispersion force
  of product differentiation, and their condition `α + β ≤ 0` is sufficient
  but not necessary there; the knife-edge `γ = 0` is excluded here, and with
  equal fundamentals every split is then an equilibrium.)
* `agglomeration_concentration`, `agglomeration_multiple`: if agglomeration
  dominates (`γ < 0`), concentrating everyone in any single location, even
  the one with the worst fundamentals, is an equilibrium (a coordination
  failure: for `γ < 0` the empty-location condition always holds); with at
  least two locations equilibria are **not unique**.
* `population_ratio`: in every interior equilibrium
  `L i / L j = (A i / A j)^{1/γ}`.

**Deviations.** No trade costs or goods trade (Allen–Arkolakis' gravity
structure is dropped; welfare is a reduced form); homogeneous workers; the
no-profitable-migration condition at empty locations is stated as a limit of
small entering populations.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

noncomputable section

namespace Econ
namespace Agglomeration

open Filter Topology Finset Real

/-- Fundamentals. -/
structure Geography (ι : Type*) [Fintype ι] where
  A : ι → ℝ
  Lbar : ℝ
  hA : ∀ i, 0 < A i
  hL : 0 < Lbar

namespace Geography

variable {ι : Type*} [Fintype ι] (G : Geography ι)

/-- Welfare in location `i` with population `L`. -/
def welfare (γ : ℝ) (i : ι) (L : ℝ) : ℝ := G.A i * L ^ (-γ)

/-- Spatial equilibrium. -/
def IsEq (γ : ℝ) (L : ι → ℝ) (W : ℝ) : Prop :=
  (∀ i, 0 ≤ L i) ∧ ∑ i, L i = G.Lbar ∧ (∀ i, 0 < L i → G.welfare γ i (L i) = W) ∧
    ∀ i, L i = 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.welfare γ i ε ≤ W

/-- `Σ_j A j^{1/γ}`. -/
def S (γ : ℝ) : ℝ := ∑ j, G.A j ^ (1 / γ)

/-- The interior equilibrium population. -/
def Lstar (γ : ℝ) (i : ι) : ℝ := G.Lbar * G.A i ^ (1 / γ) / G.S γ

/-- The interior equilibrium welfare. -/
def Wstar (γ : ℝ) : ℝ := (G.Lbar / G.S γ) ^ (-γ)

theorem S_pos [Nonempty ι] (γ : ℝ) : 0 < G.S γ :=
  Finset.sum_pos (fun j _ => rpow_pos_of_pos (G.hA j) _) univ_nonempty

theorem Lstar_pos [Nonempty ι] (γ : ℝ) (i : ι) : 0 < G.Lstar γ i :=
  div_pos (mul_pos G.hL (rpow_pos_of_pos (G.hA i) _)) (G.S_pos γ)

/-- **The interior equilibrium.** -/
theorem interior_eq [Nonempty ι] {γ : ℝ} (hγ : γ ≠ 0) : G.IsEq γ (G.Lstar γ) (G.Wstar γ) := by
  have hS := G.S_pos γ
  refine ⟨fun i => (G.Lstar_pos γ i).le, ?_, fun i _ => ?_, fun i h => absurd h (G.Lstar_pos γ i).ne'⟩
  · have e : ∑ i, G.Lstar γ i = G.Lbar / G.S γ * ∑ j, G.A j ^ (1 / γ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Lstar]; ring
    rw [e]
    change G.Lbar / G.S γ * G.S γ = G.Lbar
    rw [div_mul_cancel₀ _ hS.ne']
  · have hAi := G.hA i
    simp only [welfare, Lstar, Wstar]
    rw [mul_div_right_comm, mul_rpow (div_pos G.hL hS).le (rpow_pos_of_pos hAi _).le,
      ← rpow_mul hAi.le, show 1 / γ * -γ = -1 by field_simp, rpow_neg_one]
    field_simp

/-- **Uniqueness of the interior equilibrium** (any `γ ≠ 0`). -/
theorem interior_unique_L [Nonempty ι] {γ : ℝ} (hγ : γ ≠ 0) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) (hpos : ∀ i, 0 < L i) : L = G.Lstar γ := by
  obtain ⟨-, hsum, hW, -⟩ := h
  -- `L i = W^{−1/γ} A i^{1/γ}`
  have key : ∀ i, L i = W ^ (-(1 / γ)) * G.A i ^ (1 / γ) := by
    intro i
    have hAi := G.hA i
    have e := hW i (hpos i)
    simp only [welfare] at e
    have hWpos : 0 < W := by rw [← e]; exact mul_pos hAi (rpow_pos_of_pos (hpos i) _)
    have e2 : L i ^ (-γ) = W * (G.A i)⁻¹ := by rw [← e]; field_simp
    calc L i = (L i ^ (-γ)) ^ (-(1 / γ)) := by
            rw [← rpow_mul (hpos i).le, show -γ * -(1 / γ) = 1 by field_simp, rpow_one]
      _ = W ^ (-(1 / γ)) * ((G.A i)⁻¹) ^ (-(1 / γ)) := by
            rw [e2, mul_rpow hWpos.le (inv_nonneg.2 hAi.le)]
      _ = W ^ (-(1 / γ)) * G.A i ^ (1 / γ) := by
            rw [inv_rpow hAi.le, rpow_neg hAi.le, inv_inv]
  have hS := G.S_pos γ
  have hc : W ^ (-(1 / γ)) = G.Lbar / G.S γ := by
    rw [eq_div_iff hS.ne', ← hsum, S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (key i).symm
  funext i
  rw [key i, hc, Lstar]
  ring

/-- **Uniqueness of the interior equilibrium** (population and welfare). -/
theorem interior_unique [Nonempty ι] {γ : ℝ} (hγ : γ ≠ 0) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) (hpos : ∀ i, 0 < L i) : L = G.Lstar γ ∧ W = G.Wstar γ := by
  have hL := G.interior_unique_L hγ h hpos
  refine ⟨hL, ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← h.2.2.1 i (hpos i), ← (G.interior_eq hγ).2.2.1 i (G.Lstar_pos γ i), hL]

/-- **Congestion: no location is left empty.** -/
theorem congestion_occupied {γ : ℝ} (hγ : 0 < γ) {L : ι → ℝ} {W : ℝ} (h : G.IsEq γ L W)
    (i : ι) : 0 < L i := by
  obtain ⟨hnn, -, -, hempty⟩ := h
  rcases (hnn i).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hT : Tendsto (fun ε : ℝ => ε ^ (-γ)) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hT2 : Tendsto (fun ε : ℝ => G.welfare γ i ε) (𝓝[>] 0) atTop :=
    hT.const_mul_atTop (G.hA i)
  have hbig := hT2.eventually (eventually_gt_atTop W)
  obtain ⟨ε, h1, h2⟩ := ((hempty i heq.symm).and hbig).exists
  linarith

/-- **Congestion: the equilibrium is unique.** -/
theorem congestion_unique [Nonempty ι] {γ : ℝ} (hγ : 0 < γ) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) : L = G.Lstar γ ∧ W = G.Wstar γ := by
  exact G.interior_unique hγ.ne' h (G.congestion_occupied hγ h)

/-- The distribution concentrating everyone in location `j`. -/
def concentrate [DecidableEq ι] (j : ι) : ι → ℝ := fun i => if i = j then G.Lbar else 0

/-- **Agglomeration: full concentration is an equilibrium**, in any
location. -/
theorem agglomeration_concentration [DecidableEq ι] {γ : ℝ} (hγ : γ < 0) (j : ι) :
    G.IsEq γ (G.concentrate j) (G.welfare γ j G.Lbar) := by
  have hW : 0 < G.welfare γ j G.Lbar := mul_pos (G.hA j) (rpow_pos_of_pos G.hL _)
  refine ⟨fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [concentrate]; split_ifs <;> linarith [G.hL]
  · simp [concentrate]
  · simp only [concentrate] at hi ⊢
    split_ifs at hi ⊢ with hij
    · rw [hij]
    · exact absurd hi (lt_irrefl 0)
  · -- small entering populations get almost nothing
    have hc : ContinuousAt (fun ε : ℝ => G.welfare γ i ε) 0 :=
      continuousAt_const.mul (continuousAt_rpow_const 0 (-γ) (Or.inr (by linarith)))
    have h0 : G.welfare γ i 0 = 0 := by
      simp only [welfare, zero_rpow (by linarith : -γ ≠ 0), mul_zero]
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), G.welfare γ i ε < G.welfare γ j G.Lbar :=
      hc.eventually (gt_mem_nhds (by simp only; rw [h0]; exact hW))
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun ε h => h.le

/-- **Agglomeration: multiplicity.** With two distinct locations there are
two distinct equilibria. -/
theorem agglomeration_multiple [DecidableEq ι] {γ : ℝ} (hγ : γ < 0) {j k : ι} (hjk : j ≠ k) :
    ∃ L L' : ι → ℝ, ∃ W W' : ℝ, G.IsEq γ L W ∧ G.IsEq γ L' W' ∧ L ≠ L' := by
  refine ⟨_, _, _, _, G.agglomeration_concentration hγ j, G.agglomeration_concentration hγ k,
    fun h => ?_⟩
  have := congrFun h j
  simp only [concentrate, ite_true, hjk, ite_false] at this
  linarith [G.hL]

/-- Relative populations in `Lstar`. -/
theorem Lstar_ratio [Nonempty ι] (γ : ℝ) (i j : ι) :
    G.Lstar γ i / G.Lstar γ j = (G.A i / G.A j) ^ (1 / γ) := by
  have hS := G.S_pos γ
  have hj := rpow_pos_of_pos (G.hA j) (1 / γ)
  rw [div_rpow (G.hA i).le (G.hA j).le, Lstar, Lstar]
  have := G.hL.ne'
  field_simp

/-- **Relative populations** in every interior equilibrium. -/
theorem population_ratio [Nonempty ι] {γ : ℝ} (hγ : γ ≠ 0) {L : ι → ℝ} {W : ℝ}
    (h : G.IsEq γ L W) (hpos : ∀ i, 0 < L i) (i j : ι) :
    L i / L j = (G.A i / G.A j) ^ (1 / γ) := by
  rw [(G.interior_unique hγ h hpos).1]
  exact G.Lstar_ratio γ i j

end Geography
end Agglomeration
end Econ

end
