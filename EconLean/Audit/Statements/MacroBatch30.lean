/-
# Frozen statements: Dornbusch overshooting and Balassa–Samuelson

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch30.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Open.Dornbusch
public import EconLean.Macro.Open.BalassaSamuelson

@[expose] public section

namespace Econ.Audit

open Filter Topology

theorem frozen_dornbusch30_equilibrium_iff {lam κ δ σ ν dm z0 : ℝ} (hlam : 0 < lam)
    (hκ : 0 < κ) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hν : 0 < ν) (hdm : 0 < dm) :
    Econ.Dornbusch.IsUIP lam (Econ.Dornbusch.gap ν (-dm)) (Econ.Dornbusch.gap ν z0) ∧
        Econ.Dornbusch.IsGoods lam κ δ σ (Econ.Dornbusch.gap ν (-dm)) (Econ.Dornbusch.gap ν z0) ↔
      ν = Econ.Dornbusch.νstar lam κ δ σ ∧ z0 = dm / (lam * Econ.Dornbusch.νstar lam κ δ σ) :=
  Econ.Dornbusch.equilibrium_iff hlam hκ hδ hσ hν hdm

theorem frozen_dornbusch30_overshooting {lam κ δ σ m dm : ℝ} (hlam : 0 < lam) (hκ : 0 < κ)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hdm : 0 < dm) :
    let ν := Econ.Dornbusch.νstar lam κ δ σ
    Econ.Dornbusch.pLevel m dm ν 0 = m ∧
      Econ.Dornbusch.eLevel m dm ν (dm / (lam * ν)) 0 - m = dm * (1 + 1 / (lam * ν)) ∧
      dm < Econ.Dornbusch.eLevel m dm ν (dm / (lam * ν)) 0 - m :=
  Econ.Dornbusch.overshooting hlam hκ hδ hσ hdm

theorem frozen_dornbusch30_appreciates {lam κ δ σ m dm : ℝ} (hlam : 0 < lam) (hκ : 0 < κ)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hdm : 0 < dm) :
    let ν := Econ.Dornbusch.νstar lam κ δ σ
    StrictAntiOn (Econ.Dornbusch.eLevel m dm ν (dm / (lam * ν))) (Set.Ici 0) ∧
      Tendsto (Econ.Dornbusch.eLevel m dm ν (dm / (lam * ν))) atTop (𝓝 (m + dm)) ∧
      StrictMonoOn (Econ.Dornbusch.pLevel m dm ν) (Set.Ici 0) ∧
      Tendsto (Econ.Dornbusch.pLevel m dm ν) atTop (𝓝 (m + dm)) :=
  Econ.Dornbusch.appreciates hlam hκ hδ hσ hdm

theorem frozen_bsam30_effect {α β AT AN AT' AN' r w w' pN pN' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hAT : 0 < AT) (hAN : 0 < AN) (hAT' : 0 < AT') (hAN' : 0 < AN')
    (h : Econ.BalassaSamuelson.IsEq α β AT AN r w pN)
    (h' : Econ.BalassaSamuelson.IsEq α β AT' AN' r w' pN') :
    Real.log (pN / pN') = (1 - β) / (1 - α) * Real.log (AT / AT') - Real.log (AN / AN') :=
  Econ.BalassaSamuelson.balassa_samuelson hα0 hα1 hβ0 hβ1 hAT hAN hAT' hAN' h h'

theorem frozen_bsam30_richer_dearer {α β γ AT AN AT' r w w' pN pN' : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hAT' : 0 < AT') (hAN : 0 < AN)
    (h : Econ.BalassaSamuelson.IsEq α β AT AN r w pN)
    (h' : Econ.BalassaSamuelson.IsEq α β AT' AN r w' pN') (hlt : AT' < AT) :
    pN' < pN ∧ pN' ^ γ < pN ^ γ :=
  Econ.BalassaSamuelson.richer_dearer hα0 hα1 hβ0 hβ1 hγ hAT' hAN h h' hlt

end Econ.Audit
