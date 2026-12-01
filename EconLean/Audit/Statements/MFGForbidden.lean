/-
# Frozen statements: mean field games with forbidden transitions

Headline statements of `Macro/MFG/Forbidden.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-forbidden.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever changed.
-/
module

public import EconLean.Macro.MFG.Forbidden

@[expose] public section

namespace Econ.Audit

open Finset Set Classical Econ.MFG Econ.MFG.Game

variable {X : Type*} [Fintype X] {g : Game X}

/-- Pins the definitions. -/
theorem frozen_mfgf_defs (A : ℕ → X → X → Prop) (A₁ : X → Prop) (y₀ : ℕ → X → X) (K : ℝ)
    (z : X) (p : X → ℝ) (t : ℕ) (x : X) (β : Policy X) (α : Policy X) (m : ℕ → X → ℝ) :
    forbMass A₁ p = (∑ y, if A₁ y then 0 else p y) ∧
    redirect A₁ z p = (fun y => (if A₁ y then p y else 0) + if y = z then forbMass A₁ p else 0) ∧
    g.face A t x = {p | p ∈ g.distSet ∧ ∀ y, ¬ A t x y → p y = 0} ∧
    (g.Respects A β ↔ ∀ t < g.T, ∀ x y, ¬ A t x y → β t x y = 0) ∧
    (g.IsConstrainedEquilibrium A α m ↔ α.Admissible ∧ g.Respects A α ∧
      (∀ t ≤ g.T, m t = g.flow α t) ∧
      ∀ β : Policy X, β.Admissible → g.Respects A β → g.cost α m ≤ g.cost β m) ∧
    (g.penalize A y₀ K).T = g.T ∧ (g.penalize A y₀ K).m₀ = g.m₀ ∧
    (g.penalize A y₀ K).F = g.F ∧ (g.penalize A y₀ K).G = g.G ∧
    (g.penalize A y₀ K).L = fun t x => if t < g.T then
      fun p => g.L t x (redirect (A t x) (y₀ t x) p) + K * forbMass (A t x) p else 0 :=
  ⟨rfl, rfl, rfl, Iff.rfl,
    ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Pins the one-way road example. -/
theorem frozen_mfgf_oneWay_defs :
    oneWay.T = 1 ∧ oneWay.m₀ = (fun _ => 1 / 2) ∧ oneWay.L = (fun _ _ _ => 0) ∧
    oneWay.F = (fun _ _ _ => 0) ∧ oneWay.G = (fun _ x => if x = 1 then 1 else 0) ∧
    (∀ t x y, oneWayA t x y ↔ x = 0 ∨ y = 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl⟩

theorem frozen_mfgf_forbMass_apply (A : X → Prop) (p : X → ℝ) :
    forbMass A p = ∑ y, if A y then 0 else p y :=
  Econ.MFG.forbMass_apply A p

theorem frozen_mfgf_redirect_apply (A : X → Prop) (y₀ : X) (p : X → ℝ) (y : X) :
    redirect A y₀ p y = (if A y then p y else 0) + if y = y₀ then forbMass A p else 0 :=
  Econ.MFG.redirect_apply A y₀ p y

theorem frozen_mfgf_forbMass_eq_zero {A : X → Prop} {p : X → ℝ} (hp : ∀ y, ¬ A y → p y = 0) :
    forbMass A p = 0 :=
  Econ.MFG.forbMass_eq_zero hp

theorem frozen_mfgf_forbMass_nonneg {A : X → Prop} {p : X → ℝ} (hp : ∀ y, 0 ≤ p y) : 0 ≤ forbMass A p :=
  Econ.MFG.forbMass_nonneg hp

theorem frozen_mfgf_le_forbMass {A : X → Prop} {p : X → ℝ} (hp : ∀ y, 0 ≤ p y) {y : X} (hy : ¬ A y) :
    p y ≤ forbMass A p :=
  Econ.MFG.le_forbMass hp hy

theorem frozen_mfgf_redirect_eq_self {A : X → Prop} (y₀ : X) {p : X → ℝ} (hp : ∀ y, ¬ A y → p y = 0) :
    redirect A y₀ p = p :=
  Econ.MFG.redirect_eq_self y₀ hp

theorem frozen_mfgf_forbMass_redirect {A : X → Prop} {y₀ : X} (hy₀ : A y₀) (p : X → ℝ) :
    forbMass A (redirect A y₀ p) = 0 :=
  Econ.MFG.forbMass_redirect hy₀ p

theorem frozen_mfgf_sum_redirect_mul (A : X → Prop) (y₀ : X) (p W : X → ℝ) :
    ∑ y, redirect A y₀ p y * W y =
      ∑ y, (if A y then p y else 0) * W y + forbMass A p * W y₀ :=
  Econ.MFG.sum_redirect_mul A y₀ p W

theorem frozen_mfgf_sum_redirect_mul_le {A : X → Prop} (y₀ : X) {p W : X → ℝ} (hp : ∀ y, 0 ≤ p y)
    {C : ℝ} (hW : ∀ y, |W y| ≤ C) :
    ∑ y, redirect A y₀ p y * W y ≤ ∑ y, p y * W y + 2 * C * forbMass A p :=
  Econ.MFG.sum_redirect_mul_le y₀ hp hW

theorem frozen_mfgf_exists_common_bound {ι : Type*} [Fintype ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i c c', c ≤ c' → P i c → P i c') (h : ∀ i, ∃ c, P i c) : ∃ c, ∀ i, P i c :=
  Econ.MFG.exists_common_bound hmono h

theorem frozen_mfgf_isCompact_face (A : ℕ → X → X → Prop) (t : ℕ) (x : X) : IsCompact (g.face A t x) :=
  Econ.MFG.Game.isCompact_face A t x

theorem frozen_mfgf_face_subset (A : ℕ → X → X → Prop) (t : ℕ) (x : X) : g.face A t x ⊆ g.distSet :=
  Econ.MFG.Game.face_subset A t x

theorem frozen_mfgf_redirect_mem_face {A : ℕ → X → X → Prop} {t : ℕ} {x y₀ : X} (hy₀ : A t x y₀)
    {p : X → ℝ} (hp : p ∈ g.distSet) : redirect (A t x) y₀ p ∈ g.face A t x :=
  Econ.MFG.Game.redirect_mem_face hy₀ hp

theorem frozen_mfgf_penalize_L {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {t : ℕ} (ht : t < g.T)
    (x : X) (p : X → ℝ) :
    (g.penalize A y₀ K).L t x p =
      g.L t x (redirect (A t x) (y₀ t x) p) + K * forbMass (A t x) p :=
  Econ.MFG.Game.penalize_L ht x p

theorem frozen_mfgf_penalize_L_of_zero {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {t : ℕ}
    (ht : t < g.T) (x : X) {p : X → ℝ} (hp : ∀ y, ¬ A t x y → p y = 0) :
    (g.penalize A y₀ K).L t x p = g.L t x p :=
  Econ.MFG.Game.penalize_L_of_zero ht x hp

theorem frozen_mfgf_J_congr {g h : Game X} (hT : g.T = h.T) (hF : g.F = h.F) (hG : g.G = h.G)
    {β β' : Policy X} (m : ℕ → X → ℝ) {t₀ : ℕ}
    (hrow : ∀ s, t₀ ≤ s → s < g.T → ∀ x, β s x = β' s x ∧ g.L s x (β s x) = h.L s x (β' s x)) :
    ∀ t, t₀ ≤ t → ∀ x, g.J β m t x = h.J β' m t x :=
  Econ.MFG.Game.J_congr hT hF hG m hrow

theorem frozen_mfgf_flow_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} (β : Policy X)
    (t : ℕ) : (g.penalize A y₀ K).flow β t = g.flow β t :=
  Econ.MFG.Game.flow_penalize β t

theorem frozen_mfgf_J_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {β : Policy X}
    (hβ : g.Respects A β) (m : ℕ → X → ℝ) (t : ℕ) (x : X) :
    (g.penalize A y₀ K).J β m t x = g.J β m t x :=
  Econ.MFG.Game.J_penalize hβ m t x

theorem frozen_mfgf_cost_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ} {β : Policy X}
    (hβ : g.Respects A β) (m : ℕ → X → ℝ) :
    (g.penalize A y₀ K).cost β m = g.cost β m :=
  Econ.MFG.Game.cost_penalize hβ m

theorem frozen_mfgf_continuousOn_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X}
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x)) (K : ℝ) (t : ℕ) (x : X) :
    ContinuousOn ((g.penalize A y₀ K).L t x) g.distSet :=
  Econ.MFG.Game.continuousOn_penalize hy₀ hLc K t x

theorem frozen_mfgf_convexOn_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X}
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x)) (K : ℝ) (t : ℕ)
    (ht : t < g.T) (x : X) : ConvexOn ℝ g.distSet ((g.penalize A y₀ K).L t x) :=
  Econ.MFG.Game.convexOn_penalize hy₀ hLconv K t ht x

theorem frozen_mfgf_J_ge_of_bound (h : Game X) {β : Policy X} (hβ : β.Admissible) (m : ℕ → X → ℝ)
    {c d : ℝ} (hc : ∀ t < h.T, ∀ x, -c ≤ h.F t (m t) x + h.L t x (β t x))
    (hd : ∀ x, -d ≤ h.G (m h.T) x) :
    ∀ n t, h.T - t = n → ∀ x, -(n * c + d) ≤ h.J β m t x :=
  Econ.MFG.Game.J_ge_of_bound h hβ m hc hd

theorem frozen_mfgf_J_le_of_bound (h : Game X) {β : Policy X} (hβ : β.Admissible) (m : ℕ → X → ℝ)
    {c d : ℝ} (hc : ∀ t < h.T, ∀ x, h.F t (m t) x + h.L t x (β t x) ≤ c)
    (hd : ∀ x, h.G (m h.T) x ≤ d) :
    ∀ n t, h.T - t = n → ∀ x, h.J β m t x ≤ n * c + d :=
  Econ.MFG.Game.J_le_of_bound h hβ m hc hd

theorem frozen_mfgf_penalty_exact (A : ℕ → X → X → Prop) (y₀ : ℕ → X → X)
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ K₀, ∀ K > K₀, ∀ α m, (g.penalize A y₀ K).IsBellmanOptimal α m →
      (∀ t ≤ g.T, m t ∈ g.distSet) → g.Respects A α :=
  Econ.MFG.Game.penalty_exact A y₀ hy₀ hLc hF hG

theorem frozen_mfgf_penalty_exact_iff (A : ℕ → X → X → Prop) (y₀ : ℕ → X → X)
    (hy₀ : ∀ t < g.T, ∀ x, A t x (y₀ t x))
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ K₀, ∀ K > K₀, ∀ α m, (∀ t ≤ g.T, m t ∈ g.distSet) →
      ((g.penalize A y₀ K).IsBellmanOptimal α m ↔
        α.Admissible ∧ g.Respects A α ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible →
          g.Respects A β → g.J α m t x ≤ g.J β m t x) :=
  Econ.MFG.Game.penalty_exact_iff A y₀ hy₀ hLc hF hG

theorem frozen_mfgf_exists_constrained_equilibrium (A : ℕ → X → X → Prop)
    (hA : ∀ t < g.T, ∀ x, ∃ y, A t x y)
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsConstrainedEquilibrium A α m ∧
      ∀ t ≤ g.T, ∀ x, ∀ β : Policy X, β.Admissible → g.Respects A β →
        g.J α m t x ≤ g.J β m t x :=
  Econ.MFG.Game.exists_constrained_equilibrium A hA hLc hLconv hF hG

theorem frozen_mfgf_isConstrainedEquilibrium_true_iff {α : Policy X} {m : ℕ → X → ℝ} :
    g.IsConstrainedEquilibrium (fun _ _ _ => True) α m ↔ g.IsEquilibrium α m :=
  Econ.MFG.Game.isConstrainedEquilibrium_true_iff

theorem frozen_mfgf_constrained_sum_nonpos {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m') :
    ∑ t ∈ range g.T, ∑ x, (g.F t (m t) x - g.F t (m' t) x) * (m t x - m' t x) +
      ∑ x, (g.G (m g.T) x - g.G (m' g.T) x) * (m g.T x - m' g.T x) ≤ 0 :=
  Econ.MFG.Game.constrained_sum_nonpos h h'

theorem frozen_mfgf_constrained_lasryLions {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m')
    (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : Monotone' g.G) :
    ∀ t < g.T, m t = m' t :=
  Econ.MFG.Game.constrained_lasryLions h h' hF hG

theorem frozen_mfgf_constrained_common_path {A : ℕ → X → X → Prop} {α α' : Policy X} {m m' : ℕ → X → ℝ}
    (h : g.IsConstrainedEquilibrium A α m) (h' : g.IsConstrainedEquilibrium A α' m')
    (hF : ∀ t < g.T, StrictMonotone' (g.F t)) (hG : StrictMonotone' g.G) :
    ∀ t ≤ g.T, m t = m' t :=
  Econ.MFG.Game.constrained_common_path h h' hF hG

theorem frozen_mfgf_face_true (t : ℕ) (x : X) : g.face (fun _ _ _ => True) t x = g.distSet :=
  Econ.MFG.Game.face_true t x

theorem frozen_mfgf_exists_unique_constrained_path (A : ℕ → X → X → Prop)
    (hA : ∀ t < g.T, ∀ x, ∃ y, A t x y)
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) (g.face A t x))
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ (g.face A t x) (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsConstrainedEquilibrium A α m ∧
      ∀ α' m', g.IsConstrainedEquilibrium A α' m' → ∀ t ≤ g.T, m' t = m t :=
  Econ.MFG.Game.exists_unique_constrained_path A hA hLc hLconv hF hG hFm hGm

theorem frozen_mfgf_not_respects_of_empty {A : ℕ → X → X → Prop} {t : ℕ} (ht : t < g.T) {x : X}
    (hx : ∀ y, ¬ A t x y) {β : Policy X} (hβ : β.Admissible) : ¬ g.Respects A β :=
  Econ.MFG.Game.not_respects_of_empty ht hx hβ

theorem frozen_mfgf_not_exists_constrained_equilibrium {A : ℕ → X → X → Prop} {t : ℕ} (ht : t < g.T)
    {x : X} (hx : ∀ y, ¬ A t x y) : ¬ ∃ α m, g.IsConstrainedEquilibrium A α m :=
  Econ.MFG.Game.not_exists_constrained_equilibrium ht hx

theorem frozen_mfgf_oneWay_cost (β : Policy (Fin 2)) (m : ℕ → Fin 2 → ℝ) :
    oneWay.cost β m = 1 / 2 * β 0 0 1 + 1 / 2 * β 0 1 1 :=
  Econ.MFG.oneWay_cost β m

theorem frozen_mfgf_oneWay_flow_stay (t : ℕ) : oneWay.flow stay t = fun _ => 1 / 2 :=
  Econ.MFG.oneWay_flow_stay t

theorem frozen_mfgf_oneWay_constrained :
    oneWay.IsConstrainedEquilibrium oneWayA stay (fun _ _ => 1 / 2) ∧
      ∀ α m, oneWay.IsConstrainedEquilibrium oneWayA α m → ¬ oneWay.IsEquilibrium α m :=
  Econ.MFG.oneWay_constrained

end Econ.Audit
