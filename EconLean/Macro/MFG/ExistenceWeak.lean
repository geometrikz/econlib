/-
# Mean field equilibrium existence under weakened continuity

Refines `MFG/Existence` and `MFG/Bellman`, whose hypotheses ask for continuity
(and convexity) at **all** dates and continuity of `F t`, `G` on **all** of
`X → ℝ`. Only dates `t < T` and distributions matter for the game. Here:

* `L t x` is continuous and convex on the simplex for `t < T` only;
* `F t` (`t < T`) and `G` are continuous **on the simplex** only.

**Results.** `exists_equilibrium_of_simplex`,
`exists_bellman_equilibrium_of_simplex` and `exists_unique_path_of_simplex`
are the theorems of `MFG/Existence` and `MFG/Bellman` under these hypotheses.

**Proof.** Replace the game by a modified game `g.regularize` with the same
horizon and initial distribution, the same `L t` for `t < T` (and `0` after),
and with `F t`, `G` replaced by continuous extensions from the simplex to all
of `X → ℝ` (Tietze extension, coordinatewise). The modified game satisfies the
old hypotheses. It has the same flows, and, given the new hypotheses, the same
population costs and the same individual costs-to-go against any path of
distributions (`cost_regularize`, `J_regularize`). So its equilibria, and its
Bellman-optimal equilibria, are equilibria (Bellman-optimal ones) of the
original game; only this direction is proved and needed.

The hypotheses are sufficient, not necessary: "weakened" means weaker than
those of `MFG/Existence` and `MFG/Bellman`.
-/
module

public import EconLean.Macro.MFG.Bellman
public import Mathlib.Topology.TietzeExtension

@[expose] public section

namespace Econ

namespace MFG

open Finset Set

variable {X : Type*} [Fintype X]

namespace Game

variable (g : Game X)

theorem convex_distSet : Convex ℝ g.distSet := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2,
      mul_one, hab]

/-- A map continuous on the simplex has a continuous extension to `X → ℝ`. -/
theorem exists_continuous_extension {f : (X → ℝ) → X → ℝ} (hf : ContinuousOn f g.distSet) :
    ∃ f' : (X → ℝ) → X → ℝ, Continuous f' ∧ EqOn f' f g.distSet := by
  obtain ⟨f', hf'⟩ := ContinuousMap.exists_restrict_eq g.isCompact_distSet.isClosed
    ⟨g.distSet.domRestrict f, hf.domRestrict⟩
  refine ⟨f', f'.continuous, fun m hm => ?_⟩
  have := congrArg (fun φ : C(g.distSet, X → ℝ) => φ ⟨m, hm⟩) hf'
  exact this

/-- Continuous extensions of the congestion and terminal costs. -/
noncomputable def extF (t : ℕ) : (X → ℝ) → X → ℝ :=
  open Classical in
  if h : t < g.T ∧ ContinuousOn (g.F t) g.distSet then
    Classical.choose (g.exists_continuous_extension h.2)
  else 0

noncomputable def extG : (X → ℝ) → X → ℝ :=
  open Classical in
  if h : ContinuousOn g.G g.distSet then Classical.choose (g.exists_continuous_extension h)
  else 0

/-- The **regularized game**: control costs cut off at `T`, and congestion and
terminal costs replaced by continuous extensions from the simplex. -/
noncomputable def regularize : Game X :=
  { g with
    L := fun t x => if t < g.T then g.L t x else 0
    F := g.extF
    G := g.extG }

variable {g}

theorem continuous_extF (t : ℕ) : Continuous (g.extF t) := by
  unfold extF
  split_ifs with h
  · exact (Classical.choose_spec (g.exists_continuous_extension h.2)).1
  · exact continuous_const

theorem extF_eq {t : ℕ} (ht : t < g.T) (hF : ContinuousOn (g.F t) g.distSet) {m : X → ℝ}
    (hm : m ∈ g.distSet) : g.extF t m = g.F t m := by
  unfold extF
  rw [dite_eq_left (show t < g.T ∧ ContinuousOn (g.F t) g.distSet from ⟨ht, hF⟩)]
  exact (Classical.choose_spec (g.exists_continuous_extension hF)).2 hm

theorem continuous_extG : Continuous g.extG := by
  unfold extG
  split_ifs with h
  · exact (Classical.choose_spec (g.exists_continuous_extension h)).1
  · exact continuous_const

theorem extG_eq (hG : ContinuousOn g.G g.distSet) {m : X → ℝ} (hm : m ∈ g.distSet) :
    g.extG m = g.G m := by
  unfold extG
  rw [dite_eq_left hG]
  exact (Classical.choose_spec (g.exists_continuous_extension hG)).2 hm

theorem flow_regularize (β : Policy X) (t : ℕ) : g.regularize.flow β t = g.flow β t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    show ∑ x, g.regularize.flow β t x * β t x y = ∑ x, g.flow β t x * β t x y
    rw [ih]

/-- Against a path of distributions, the regularized game has the same
population costs. -/
theorem cost_regularize (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {m : ℕ → X → ℝ} (hm : ∀ t ≤ g.T, m t ∈ g.distSet)
    (β : Policy X) : g.regularize.cost β m = g.cost β m := by
  unfold cost controlCost envCost
  simp only [flow_regularize]
  have e1 : ∑ t ∈ range g.regularize.T, ∑ x, g.flow β t x * g.regularize.L t x (β t x) =
      ∑ t ∈ range g.T, ∑ x, g.flow β t x * g.L t x (β t x) :=
    sum_congr rfl fun t ht => sum_congr rfl fun x _ => by
      show _ * (if t < g.T then g.L t x else 0) (β t x) = _
      rw [ite_eq_left (mem_range.1 ht)]
  have e2 : ∑ t ∈ range g.regularize.T, ∑ x, g.flow β t x * g.regularize.F t (m t) x =
      ∑ t ∈ range g.T, ∑ x, g.flow β t x * g.F t (m t) x :=
    sum_congr rfl fun t ht => sum_congr rfl fun x _ => by
      have ht' := mem_range.1 ht
      show _ * g.extF t (m t) x = _
      rw [extF_eq ht' (hF t ht') (hm t ht'.le)]
  have e3 : ∑ x, g.flow β g.regularize.T x * g.regularize.G (m g.regularize.T) x =
      ∑ x, g.flow β g.T x * g.G (m g.T) x :=
    sum_congr rfl fun x _ => by
      show _ * g.extG (m g.T) x = _
      rw [extG_eq hG (hm g.T le_rfl)]; rfl
  rw [e1, e2, e3]

/-- Against a path of distributions, the regularized game has the same
individual costs-to-go. -/
theorem J_regularize (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {m : ℕ → X → ℝ} (hm : ∀ t ≤ g.T, m t ∈ g.distSet)
    (β : Policy X) : ∀ t x, g.regularize.J β m t x = g.J β m t x := by
  suffices ∀ n t, g.T - t = n → ∀ x, g.regularize.J β m t x = g.J β m t x from
    fun t x => this _ t rfl x
  intro n
  induction n with
  | zero =>
    intro t ht x
    rw [g.regularize.J_of_ge β m (show g.T ≤ t by omega), g.J_of_ge β m (by omega)]
    exact extG_eq hG (hm g.T le_rfl) ▸ rfl
  | succ n ih =>
    intro t ht x
    have hlt : t < g.T := by omega
    rw [g.regularize.J_of_lt β m (show t < g.regularize.T from hlt), g.J_of_lt β m hlt]
    have hL : g.regularize.L t x = g.L t x := ite_eq_left hlt
    have hF' : g.regularize.F t (m t) x = g.F t (m t) x := by
      show g.extF t (m t) x = _
      rw [extF_eq hlt (hF t hlt) (hm t hlt.le)]
    rw [hL, hF']
    congr 1
    exact sum_congr rfl fun y _ => by rw [ih (t + 1) (by omega) y]

theorem continuousOn_L_regularize (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet) :
    ∀ t x, ContinuousOn (g.regularize.L t x) g.regularize.distSet := fun t x => by
  show ContinuousOn (if t < g.T then g.L t x else 0) g.distSet
  split_ifs with h
  · exact hLc t h x
  · exact continuousOn_const

theorem convexOn_L_regularize (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x)) :
    ∀ t x, ConvexOn ℝ g.regularize.distSet (g.regularize.L t x) := fun t x => by
  show ConvexOn ℝ g.distSet (if t < g.T then g.L t x else 0)
  split_ifs with h
  · exact hLconv t h x
  · exact convexOn_const 0 g.convex_distSet

/-- Equilibria of the regularized game are equilibria of the game. -/
theorem isEquilibrium_of_regularize (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {α : Policy X} {m : ℕ → X → ℝ}
    (h : g.regularize.IsEquilibrium α m) :
    g.IsEquilibrium α m ∧ ∀ t ≤ g.T, m t ∈ g.distSet := by
  have hc : ∀ t ≤ g.T, m t = g.flow α t := fun t ht => by
    rw [h.consistent t ht, flow_regularize]
  have hm : ∀ t ≤ g.T, m t ∈ g.distSet := fun t ht => by
    rw [hc t ht]; exact g.flow_isDist h.admissible t
  refine ⟨⟨h.admissible, hc, fun β hβ => ?_⟩, hm⟩
  rw [← cost_regularize hF hG hm, ← cost_regularize hF hG hm]
  exact h.optimal β hβ

/-- **Existence of a mean field equilibrium under weakened hypotheses**: each
`L t x` (`t < T`) convex and continuous on the simplex, each `F t` (`t < T`)
and `G` continuous on the simplex. -/
theorem exists_equilibrium_of_simplex
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsEquilibrium α m := by
  obtain ⟨α, m, h⟩ := g.regularize.exists_equilibrium (continuousOn_L_regularize hLc)
    (convexOn_L_regularize hLconv) continuous_extF continuous_extG
  exact ⟨α, m, (isEquilibrium_of_regularize hF hG h).1⟩

/-- **Existence of a Bellman-optimal mean field equilibrium under weakened
hypotheses.** -/
theorem exists_bellman_equilibrium_of_simplex
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet) :
    ∃ α m, g.IsEquilibrium α m ∧ g.IsBellmanOptimal α m := by
  obtain ⟨α, m, h, hb⟩ := g.regularize.exists_bellman_equilibrium
    (continuousOn_L_regularize hLc) (convexOn_L_regularize hLconv) continuous_extF
    continuous_extG
  obtain ⟨h', hm⟩ := isEquilibrium_of_regularize hF hG h
  refine ⟨α, m, h', hb.1, fun t ht x β hβ => ?_⟩
  rw [← J_regularize hF hG hm, ← J_regularize hF hG hm]
  exact hb.2 t ht x β hβ

/-- **Existence and uniqueness of the equilibrium path under weakened
hypotheses** (Lasry–Lions): as `exists_equilibrium_of_simplex`, with every
`F t` (`t < T`) and `G` strictly monotone on distributions. -/
theorem exists_unique_path_of_simplex
    (hLc : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) g.distSet)
    (hLconv : ∀ t < g.T, ∀ x, ConvexOn ℝ g.distSet (g.L t x))
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    (hFm : ∀ t < g.T, StrictMonotone' (g.F t)) (hGm : StrictMonotone' g.G) :
    ∃ α m, g.IsEquilibrium α m ∧
      ∀ α' m', g.IsEquilibrium α' m' → ∀ t ≤ g.T, m' t = m t := by
  obtain ⟨α, m, h⟩ := exists_equilibrium_of_simplex hLc hLconv hF hG
  exact ⟨α, m, h, fun α' m' h' => (g.lasryLions_common_path h' h hFm hGm).1⟩

end Game
end MFG
end Econ
