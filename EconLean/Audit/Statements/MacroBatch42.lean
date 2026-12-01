/-
# Frozen statements: the Cass–Balasko–Shell criterion

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch42.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.OLG.CassCriterion

@[expose] public section

namespace Econ.Audit

open Econ.OLG

theorem frozen_cbs42_criterion (S : Samuelson) {x : Samuelson.Allocation} (hx : S.IsFeasible x)
    (hclear : ∀ t, x.young t + x.old t = S.ω₁ + S.ω₂) {m : ℝ} (hm : 0 < m)
    (hmy : ∀ t, m ≤ x.young t) :
    S.IsParetoOptimal x ↔ ¬Summable fun t => 1 / S.mrsPrice x t :=
  S.isParetoOptimal_iff_not_summable hx hclear hm hmy

theorem frozen_cbs42_efficient (S : Samuelson) {x : Samuelson.Allocation} (hx : S.IsFeasible x)
    (hclear : ∀ t, x.young t + x.old t = S.ω₁ + S.ω₂)
    (hdiv : ¬Summable fun t => 1 / S.mrsPrice x t) : S.IsParetoOptimal x :=
  S.isParetoOptimal_of_not_summable hx hclear hdiv

theorem frozen_cbs42_price_eq (S : Samuelson) {q : ℕ → ℝ} {M : ℝ} {x : Samuelson.Allocation}
    (h : S.IsWalrasEquilibrium q M x) (t : ℕ) : q t = q 0 * S.mrsPrice x t :=
  S.price_eq_of_isWalrasEquilibrium h t

theorem frozen_cbs42_ce (S : Samuelson) {q : ℕ → ℝ} {M : ℝ} {x : Samuelson.Allocation}
    (h : S.IsWalrasEquilibrium q M x) :
    S.IsParetoOptimal x ↔ ¬Summable fun t => 1 / q t :=
  S.cass_criterion h

theorem frozen_cbs42_autarky (S : Samuelson) :
    S.IsWalrasEquilibrium (fun t => (S.β * S.ω₁ / S.ω₂) ^ t) 0 S.autarky ∧
      (S.IsParetoOptimal S.autarky ↔ S.β * S.ω₁ ≤ S.ω₂) :=
  ⟨S.autarky_isWalrasEquilibrium, S.autarky_isParetoOptimal_iff⟩

theorem frozen_cbs42_golden (S : Samuelson) :
    S.IsParetoOptimal S.golden ∧
      ((∃ q M, S.IsWalrasEquilibrium q M S.golden) ↔ S.ω₂ ≤ S.β * S.ω₁) :=
  ⟨S.golden_isParetoOptimal, S.golden_isWalrasEquilibrium_iff⟩

theorem frozen_cbs42_monetary (S : Samuelson) {M p : ℝ} (hM : 0 < M)
    (h : S.IsMonetaryEquilibrium M p) :
    S.IsWalrasEquilibrium (fun _ => 1) (M / p) (S.monetaryAllocation M p) ∧
      S.IsParetoOptimal (S.monetaryAllocation M p) := by
  refine ⟨S.isWalrasEquilibrium_of_isMonetaryEquilibrium h, ?_⟩
  rw [(S.monetaryEquilibrium_eq_golden_and_dominates hM h).1]
  exact S.golden_isParetoOptimal

theorem frozen_cbs42_samuelson (S : Samuelson) (h : S.ω₂ < S.β * S.ω₁) :
    S.IsWalrasEquilibrium (fun t => (S.β * S.ω₁ / S.ω₂) ^ t) 0 S.autarky ∧
      ¬S.IsParetoOptimal S.autarky ∧
      0 < S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂ ∧
      S.IsWalrasEquilibrium (fun _ => 1) (S.β * (S.ω₁ + S.ω₂) / (1 + S.β) - S.ω₂) S.golden ∧
      S.IsParetoOptimal S.golden :=
  S.samuelson_case h

end Econ.Audit
