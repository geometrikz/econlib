/-
# Frozen statements: Becker's irrational consumers

Headline statements of `Bridges/Behavioral/Becker.lean`, copied verbatim after
the context-isolated adversarial review (record in `Audit/REVIEW-becker.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Behavioral.Becker

@[expose] public section

namespace Econ.Audit

open Finset MeasureTheory Econ.Becker

theorem frozen_becker_isShare_iff {ι : Type*} [Fintype ι] (σ : ι → ℝ) :
    IsShare σ ↔ (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1 :=
  Iff.rfl

theorem frozen_becker_shareDemand_eq {ι : Type*} [Fintype ι] (σ p : ι → ℝ) (w : ℝ) (i : ι) :
    shareDemand σ p w i = σ i * w / p i :=
  rfl

theorem frozen_becker_aggDemand_eq {ι A : Type*} [Fintype ι] [Fintype A] (σ : A → ι → ℝ)
    (w : A → ℝ) (p : ι → ℝ) (i : ι) :
    aggDemand σ w p i = ∑ a, shareDemand (σ a) p (w a) i :=
  rfl

theorem frozen_becker_avgShare_eq {ι A : Type*} [Fintype ι] [Fintype A] (σ : A → ι → ℝ)
    (w : A → ℝ) (i : ι) :
    avgShare σ w i = (∑ a, σ a i * w a) / ∑ a, w a :=
  rfl

theorem frozen_becker_cost_shareDemand {ι : Type*} [Fintype ι] {σ p : ι → ℝ} (hσ : IsShare σ)
    (hp : PositivePrices p) (w : ℝ) :
    cost p (shareDemand σ p w) = w :=
  cost_shareDemand hσ hp w

theorem frozen_becker_compensated_law_shareDemand {ι : Type*} [Fintype ι] {σ p p' : ι → ℝ}
    (hσ : IsShare σ) (hp : PositivePrices p) (hp' : PositivePrices p') {w : ℝ} (hw : 0 ≤ w) :
    cost (p' - p) (shareDemand σ p' (cost p' (shareDemand σ p w)) - shareDemand σ p w) ≤ 0 :=
  compensated_law_shareDemand hσ hp hp' hw

theorem frozen_becker_aggDemand_eq_cdDemand {ι A : Type*} [Fintype ι] [Fintype A]
    {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a)) (hW : 0 < ∑ a, w a) (p : ι → ℝ) :
    aggDemand σ w p = cdDemand (avgShare σ w) p (∑ a, w a) :=
  aggDemand_eq_cdDemand hσ hW p

theorem frozen_becker_demand_aggDemand {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty ι]
    {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hW : 0 < ∑ a, w a) (hpos : ∀ i, 0 < avgShare σ w i) {p : ι → ℝ} (hp : PositivePrices p) :
    demand (prefOf (cobbDouglas (avgShare σ w))) p (∑ a, w a) = {aggDemand σ w p} :=
  demand_aggDemand hσ hW hpos hp

theorem frozen_becker_aggDemand_strictAnti {ι A : Type*} [Fintype A] {σ : A → ι → ℝ}
    {w : A → ℝ} (i : ι) (hpos : 0 < ∑ a, σ a i * w a) {p p' : ι → ℝ} (hp : 0 < p i)
    (hlt : p i < p' i) :
    aggDemand σ w p' i < aggDemand σ w p i :=
  aggDemand_strictAnti i hpos hp hlt

theorem frozen_becker_compensated_law_aggDemand {ι A : Type*} [Fintype ι] [Fintype A]
    {σ : A → ι → ℝ} {w : A → ℝ} (hσ : ∀ a, IsShare (σ a))
    (hw : ∀ a, 0 ≤ w a) {p p' : ι → ℝ} (hp : PositivePrices p) (hp' : PositivePrices p') :
    cost (p' - p) (aggDemand σ (fun a => cost p' (shareDemand (σ a) p (w a))) p' -
      aggDemand σ w p) ≤ 0 :=
  compensated_law_aggDemand hσ hw hp hp'

theorem frozen_becker_integral_share {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (hs : ∀ᵐ σ ∂ν, IsShare σ)
    (hsym : ∀ e : Equiv.Perm ι, ν.map (fun σ : ι → ℝ => σ ∘ e) = ν) (i : ι) :
    ∫ σ, σ i ∂ν = 1 / Fintype.card ι :=
  integral_share ν hs hsym i

theorem frozen_becker_integral_shareDemand {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (hs : ∀ᵐ σ ∂ν, IsShare σ)
    (hsym : ∀ e : Equiv.Perm ι, ν.map (fun σ : ι → ℝ => σ ∘ e) = ν) (p : ι → ℝ) (w : ℝ)
    (i : ι) :
    ∫ σ, shareDemand σ p w i ∂ν = cdDemand (fun _ => 1) p w i :=
  integral_shareDemand ν hs hsym p w i

theorem frozen_becker_integral_shareDemand_family {ι : Type*} [Fintype ι]
    (ν : (ι → ℝ) → Measure (ι → ℝ))
    [∀ p, IsProbabilityMeasure (ν p)] (hs : ∀ p, ∀ᵐ σ ∂ν p, IsShare σ)
    (hsym : ∀ p, ∀ e : Equiv.Perm ι, (ν p).map (fun σ : ι → ℝ => σ ∘ e) = ν p) (w : ℝ) :
    (fun p i => ∫ σ, shareDemand σ p w i ∂ν p) = fun p => cdDemand (fun _ => 1) p w :=
  integral_shareDemand_family ν hs hsym w

end Econ.Audit
