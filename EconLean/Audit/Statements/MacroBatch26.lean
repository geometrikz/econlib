/-
# Frozen statements: Rogoff's conservative central banker and Poole's instrument choice

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch26.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Monetary.Rogoff
public import EconLean.Macro.Monetary.Poole

@[expose] public section

namespace Econ.Audit

theorem frozen_rogoff26_best_response_unique {lb : ℝ} (hlb : 0 ≤ lb) (k πe e π : ℝ)
    (hπ : π ≠ lb * (πe + k - e) / (1 + lb)) :
    Econ.Rogoff.bankerLoss lb k πe e (lb * (πe + k - e) / (1 + lb)) <
      Econ.Rogoff.bankerLoss lb k πe e π :=
  Econ.Rogoff.banker_best_response_unique hlb k πe e π hπ

theorem frozen_rogoff26_re_expectations {ι : Type*} [Fintype ι] (D : Econ.Rogoff.ShockDist ι)
    {lb : ℝ} (hlb : 0 ≤ lb) (k πe : ℝ) :
    πe = ∑ i, D.w i * Econ.Rogoff.policy lb k πe (D.e i) ↔ πe = lb * k :=
  Econ.Rogoff.re_expectations D hlb k πe

theorem frozen_rogoff26_socialEL_eq {ι : Type*} [Fintype ι] (D : Econ.Rogoff.ShockDist ι)
    {lb : ℝ} (hlb : 0 ≤ lb) (lam k : ℝ) :
    Econ.Rogoff.socialEL D lam k lb =
      lb ^ 2 * k ^ 2 + lam * k ^ 2 + D.σ2 * (lb ^ 2 + lam) / (1 + lb) ^ 2 :=
  Econ.Rogoff.socialEL_eq D hlb lam k

theorem frozen_rogoff26_optimal_banker {ι : Type*} [Fintype ι] (D : Econ.Rogoff.ShockDist ι)
    {lam k : ℝ} (hlam : 0 < lam) (hk : k ≠ 0) :
    ∃ lb, 0 < lb ∧ lb < lam ∧
      ∀ lb', 0 ≤ lb' → lb' ≠ lb → Econ.Rogoff.socialEL D lam k lb < Econ.Rogoff.socialEL D lam k lb' :=
  Econ.Rogoff.optimal_banker D hlam hk

theorem frozen_poole26_money_target {a c y i u v : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (y = -a * i + u ∧ 0 = y - c * i + v) ↔ y = (c * u - a * v) / (a + c) ∧ i = (u - y) / a :=
  Econ.Poole.money_target ha hc

theorem frozen_poole26_loss_money {ι : Type*} [Fintype ι] (D : Econ.Poole.ShockDist ι)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∑ s, D.w s * ((c * D.u s - a * D.v s) / (a + c)) ^ 2 =
      (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 :=
  Econ.Poole.loss_money D ha hc

theorem frozen_poole26_money_better_iff {ι : Type*} [Fintype ι] (D : Econ.Poole.ShockDist ι)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 < D.su ↔ a * D.sv < (a + 2 * c) * D.su :=
  Econ.Poole.money_better_iff D ha hc

theorem frozen_poole26_interest_better_iff {ι : Type*} [Fintype ι] (D : Econ.Poole.ShockDist ι)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    D.su < (c ^ 2 * D.su + a ^ 2 * D.sv) / (a + c) ^ 2 ↔ (a + 2 * c) * D.su < a * D.sv :=
  Econ.Poole.interest_better_iff D ha hc

end Econ.Audit
