/-
# Weak structural balance: clusterable signed networks

References. J. A. Davis (1967), "Clustering and Structural Balance in Graphs", *Human
Relations* 20(2); D. Easley and J. Kleinberg (2010), *Networks, Crowds, and Markets*,
§5.5 (cited descriptively; result numbers not checked).

**Setting.** As in `Networks/StructuralBalance.lean`: a symmetric sign
`s : V → V → Bool` (`true` = friends) on a complete graph, `s i i` irrelevant. The network
is *weakly balanced* if no triangle of distinct agents has exactly one enemy pair, i.e.
friendship is transitive across distinct agents: two friends of a common friend are
friends. Triangles of three mutual enemies are allowed.

**Results.**
* `weakBalance_iff` (Davis's clustering theorem, complete case): weak balance holds iff
  the agents can be partitioned into factions (any number of them: a `Setoid` on `V`)
  with friends exactly within factions and enemies exactly across.
* `balanced_weaklyBalanced`: balance (`StructuralBalance.Balanced`) implies weak balance.
* `clustering_unique`: the faction partition is unique.
* `all_enemies_weaklyBalanced`, `all_enemies_clustering`: three mutual enemies are weakly
  balanced, with three singleton factions (`⊥`); `weak_strictly_weaker`: so weak balance
  is strictly weaker than balance.

Only the complete-graph case of Davis's theorem (cycles in general graphs) is covered.
`WeaklyBalanced` reads as "no triangle with exactly one enemy pair" for symmetric `s`.
-/
module

public import EconLean.Networks.StructuralBalance
public import Mathlib.Order.Setoid.Basic

@[expose] public section

namespace Econ

namespace StructuralBalance

variable {V : Type*}

/-- No triangle of distinct agents has exactly one enemy pair. -/
def WeaklyBalanced (s : V → V → Bool) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i j = true → s j k = true → s i k = true

/-- The setoid `c` partitions the agents into factions: friends within, enemies across. -/
def IsClustering (s : V → V → Bool) (c : Setoid V) : Prop :=
  ∀ i j, i ≠ j → (s i j = true ↔ c i j)

/-- **Davis's clustering theorem** (complete signed graphs). -/
theorem weakBalance_iff (s : V → V → Bool) (hs : IsSymm s) :
    WeaklyBalanced s ↔ ∃ c : Setoid V, IsClustering s c := by
  constructor
  · intro hw
    let R : V → V → Prop := fun i j => i = j ∨ s i j = true
    have hR : Equivalence R := by
      refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
      · rintro i j (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [hs]; exact h)
      · rintro i j k (h | h) (h' | h')
        · exact Or.inl (h.trans h')
        · exact h ▸ Or.inr h'
        · exact h' ▸ Or.inr h
        · by_cases hij : i = j
          · exact hij ▸ Or.inr h'
          · by_cases hjk : j = k
            · exact hjk ▸ Or.inr h
            · by_cases hik : i = k
              · exact Or.inl hik
              · exact Or.inr (hw i j k hij hjk hik h h')
    refine ⟨⟨R, hR⟩, fun i j hij => ?_⟩
    change s i j = true ↔ i = j ∨ s i j = true
    exact ⟨Or.inr, fun h => h.resolve_left hij⟩
  · rintro ⟨c, hc⟩ i j k hij hjk hik h h'
    exact (hc i k hik).2 (c.trans ((hc i j hij).1 h) ((hc j k hjk).1 h'))

/-- **Balance implies weak balance.** -/
theorem balanced_weaklyBalanced (s : V → V → Bool) (hb : Balanced s) : WeaklyBalanced s := by
  intro i j k hij hjk hik h h'
  rw [hb i j k hij hjk hik, h, h']
  rfl

/-- **Three mutual enemies are weakly balanced** (but not balanced:
`all_enemies_not_balanced`). -/
theorem all_enemies_weaklyBalanced : WeaklyBalanced allEnemies := by
  intro i j k _ _ _ h
  simp [allEnemies] at h

/-- **The faction partition is unique.** -/
theorem clustering_unique (s : V → V → Bool) {c c' : Setoid V} (hc : IsClustering s c)
    (hc' : IsClustering s c') : c = c' := by
  refine Setoid.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => c'.refl i, fun _ => c.refl i⟩
  · exact (hc i j hij).symm.trans (hc' i j hij)

/-- Three mutual enemies form three singleton factions. -/
theorem all_enemies_clustering : IsClustering allEnemies ⊥ := by
  intro i j hij
  simp only [allEnemies, Bool.false_eq_true, false_iff]
  intro h
  exact hij h

/-- **Weak balance is strictly weaker than balance**, even for symmetric signs. -/
theorem weak_strictly_weaker :
    ∃ s : Fin 3 → Fin 3 → Bool, IsSymm s ∧ WeaklyBalanced s ∧ ¬ Balanced s :=
  ⟨allEnemies, fun _ _ => rfl, all_enemies_weaklyBalanced, all_enemies_not_balanced⟩

end StructuralBalance

end Econ
