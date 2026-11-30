/-
# Optimal persuasion needs at most `|Ω|` messages

Reference: E. Kamenica and M. Gentzkow (2011), "Bayesian Persuasion",
*AER* 101(6), Proposition 4 (paraphrased: an optimal signal can be taken
with at most `min{|A|, |Ω|}` realizations); this file proves the `|Ω|`
bound.

**Result.** If the sender's value `v̂` is upper semicontinuous on `Δ(Ω)`
(as in `PersuasionExistence.lean`; the hypothesis stands in for KG's
sender-preferred tie-breaking, which is what makes `v̂` u.s.c., and is not
derived here from primitives) and `μ₀` is a belief, then the value
`V μ₀` of persuasion is attained by a splitting with exactly `|Ω|`
posteriors (`exists_optimal_splitting_card`; some of them may carry zero
weight), hence by a signal with `|Ω|` messages (`exists_optimal_signal_card`).
This sharpens the `|Ω| + 2` bound of `exists_optimal_splitting`. In the
prosecutor example two messages suffice (`prosecutor_two_messages`, which
states optimality directly). Messages sent with probability zero are allowed,
so "exactly `|Ω|` messages" is the same as KG's "at most `|Ω|`".

**Proof.** Start from an optimal splitting and write
`(μ₀, V μ₀) = Σ w_i z_i` with positive weights on affinely independent
points `z_i = (ν_i, v̂ ν_i)` (Carathéodory). All `z_i` lie in the affine
hyperplane `{(ν, t) : Σ ν = 1}`, whose direction `beliefDir` has dimension
`|Ω|`, so there are at most `|Ω| + 1` of them. If there were exactly `|Ω| + 1`,
their vector span would be all of `beliefDir`, which contains the vertical
direction `(0, 1)`; moving the weights slightly along it
(`w + ε c`, still positive for small `ε`) gives a splitting of `μ₀` with value
`V μ₀ + ε`, contradicting optimality. So at most `|Ω|` points are used; padding
with zero weights (`exists_splitting_of_comb`) gives exactly `|Ω|`.

KG's other bound, `|A|` (one message per recommended action), is not
formalized here.
-/
module

public import EconLean.Information.PersuasionExistence

@[expose] public section

namespace Econ

namespace Persuasion

open Finset Filter Topology

variable {Ω : Type*} [Fintype Ω]

/-- The direction of the hyperplane `{(ν, t) : Σ ν = 1}` in `ℝ^Ω × ℝ`. -/
def beliefDir (Ω : Type*) [Fintype Ω] : Submodule ℝ ((Ω → ℝ) × ℝ) where
  carrier := {q | ∑ ω, q.1 ω = 0}
  add_mem' {a b} ha hb := by
    have ha : ∑ ω, a.1 ω = 0 := ha
    have hb : ∑ ω, b.1 ω = 0 := hb
    change ∑ ω, (a + b).1 ω = 0
    simp [sum_add_distrib, ha, hb]
  zero_mem' := by change ∑ ω, (0 : (Ω → ℝ) × ℝ).1 ω = 0; simp
  smul_mem' r a ha := by
    have ha : ∑ ω, a.1 ω = 0 := ha
    change ∑ ω, (r • a).1 ω = 0
    simp [← mul_sum, ha]

theorem mem_beliefDir {q : (Ω → ℝ) × ℝ} : q ∈ beliefDir Ω ↔ ∑ ω, q.1 ω = 0 := Iff.rfl

/-- `beliefDir` has dimension at most `|Ω|`. -/
theorem finrank_beliefDir_le [Nonempty Ω] : Module.finrank ℝ (beliefDir Ω) ≤ Fintype.card Ω := by
  have hne : beliefDir Ω ≠ ⊤ := by
    intro h
    have : ((fun _ => (1 : ℝ)), (0 : ℝ)) ∈ beliefDir Ω := h ▸ Submodule.mem_top
    rw [mem_beliefDir] at this
    simp at this
  have := Submodule.finrank_lt hne
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at this
  omega

/-- **Padding.** A convex combination of points `(ν_i, v̂ ν_i)` with posteriors
averaging to `μ₀` gives a splitting of `μ₀` with any number `M ≥ |ι|` of
posteriors and value `Σ w_i v̂ ν_i`. -/
theorem exists_splitting_of_comb {v : (Ω → ℝ) → ℝ} {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω)
    {ι : Type*} [Fintype ι] (z : ι → (Ω → ℝ) × ℝ) (w : ι → ℝ)
    (hz : ∀ i, (z i).1 ∈ beliefs Ω ∧ (z i).2 = v (z i).1) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hfst : ∀ ω, ∑ i, w i * (z i).1 ω = μ₀ ω) {M : ℕ}
    (hM : Fintype.card ι ≤ M) :
    ∃ s : Splitting μ₀, s.K = M ∧ s.value v = ∑ i, w i * (z i).2 := by
  classical
  let e : ι ↪ Fin M := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hM)
  let τ' : Fin M → ℝ := Function.extend e w 0
  let ν' : Fin M → Ω → ℝ := Function.extend e (fun i => (z i).1) fun _ => μ₀
  have hν'e : ∀ i, ν' (e i) = (z i).1 := fun i => e.injective.extend_apply _ _ i
  have hτ0 : ∀ j, 0 ≤ τ' j := by
    intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [τ', e.injective.extend_apply]; exact hw i
    · simp only [τ', Function.extend_apply' _ _ _ h, Pi.zero_apply, le_refl]
  have hν'mem : ∀ j, ν' j ∈ beliefs Ω := by
    intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [hν'e]; exact (hz i).1
    · simp only [ν', Function.extend_apply' _ _ _ h]; exact h₀
  refine ⟨⟨M, τ', ν', hτ0, ?_, hν'mem, fun ω => ?_⟩, rfl, ?_⟩
  · have := sum_extend e w (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hw1]
  · rw [sum_extend e w (fun j => ν' j ω)]
    simp only [hν'e]
    exact hfst ω
  · show ∑ k, τ' k * v (ν' k) = _
    rw [sum_extend e w (fun j => v (ν' j))]
    simp only [hν'e]
    exact sum_congr rfl fun i _ => by rw [(hz i).2]

/-- **KG Proposition 4 (`|Ω|` bound).** If `v̂` is upper semicontinuous on
`Δ(Ω)` and `μ₀` is a belief, an optimal splitting with exactly `|Ω|`
posteriors exists. -/
theorem exists_optimal_splitting_card {v : (Ω → ℝ) → ℝ}
    (hv : UpperSemicontinuousOn v (beliefs Ω)) {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω) :
    ∃ s : Splitting μ₀, s.K = Fintype.card Ω ∧ s.value v = V v μ₀ ∧
      ∀ s' : Splitting μ₀, s'.value v ≤ s.value v := by
  classical
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := h₀.2
    simp at this
  obtain ⟨s, -, hsV, hmax⟩ := exists_optimal_splitting hv h₀
  set P : Fin s.K → (Ω → ℝ) × ℝ := fun k => (s.ν k, v (s.ν k))
  have hx : ∑ k, s.τ k • P k ∈ convexHull ℝ (Set.range P) :=
    (convex_convexHull ℝ _).sum_mem (fun k _ => s.τ_nonneg k) s.τ_sum
      fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hzP : ∀ i, (z i).1 ∈ beliefs Ω ∧ (z i).2 = v (z i).1 := by
    intro i
    obtain ⟨k, hk⟩ := hz ⟨i, rfl⟩
    rw [← hk]
    exact ⟨s.ν_mem k, rfl⟩
  have hfst : ∀ ω, ∑ i, w i * (z i).1 ω = μ₀ ω := by
    intro ω
    have := congrArg (fun q => q.1 ω) hwz
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      P] at this
    rw [this, s.mean ω]
  have hsnd : ∑ i, w i * (z i).2 = s.value v := by
    have := congrArg Prod.snd hwz
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, P] at this
    rw [this]; rfl
  have hcard : Fintype.card ι ≤ Fintype.card Ω := by
    by_contra hlt
    push Not at hlt
    have hle : vectorSpan ℝ (Set.range z) ≤ beliefDir Ω := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change ∑ ω, (z i -ᵥ z j).1 ω = 0
      simp [vsub_eq_sub, sum_sub_distrib, (hzP i).1.2, (hzP j).1.2]
    have hfr := hai.finrank_vectorSpan (n := Fintype.card ι - 1) (by omega)
    have hW := finrank_beliefDir_le (Ω := Ω)
    have hle' := Submodule.finrank_mono hle
    have heq : vectorSpan ℝ (Set.range z) = beliefDir Ω :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hu : ((0 : Ω → ℝ), (1 : ℝ)) ∈ vectorSpan ℝ (Set.range z) := by
      rw [heq, mem_beliefDir]; simp
    obtain ⟨t, c, hc0, hceq⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).1 hu
    rw [weightedVSub_eq_linear_combination t hc0] at hceq
    set c' : ι → ℝ := fun i => if i ∈ t then c i else 0 with hc'
    have hc'0 : ∑ i, c' i = 0 := by
      rw [hc', sum_ite_mem, univ_inter, hc0]
    have hc'z : ∑ i, c' i • z i = ((0 : Ω → ℝ), (1 : ℝ)) := by
      rw [hceq]
      simp only [hc', ite_smul, zero_smul]
      rw [sum_ite_mem, univ_inter]
    have hc'1 : ∀ ω, ∑ i, c' i * (z i).1 ω = 0 := fun ω => by
      have := congrArg (fun q => q.1 ω) hc'z
      simpa [Prod.fst_sum, Finset.sum_apply] using this
    have hc'2 : ∑ i, c' i * (z i).2 = 1 := by
      have := congrArg Prod.snd hc'z
      simpa [Prod.snd_sum] using this
    -- a small perturbation of the weights
    have hιne : (univ : Finset ι).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, univ_eq_empty_iff] at h
      simp at hw1
    set m := univ.inf' hιne w with hm
    have hm0 : 0 < m := (lt_inf'_iff hιne).2 fun i _ => hw i
    set C := ∑ i, |c' i| + 1 with hC
    have hC0 : 0 < C := by
      have : 0 ≤ ∑ i, |c' i| := sum_nonneg fun i _ => abs_nonneg _
      linarith
    set ε := m / C with hε
    have hε0 : 0 < ε := div_pos hm0 hC0
    have hεC : ε * C = m := div_mul_cancel₀ m hC0.ne'
    have hpos : ∀ i, 0 ≤ w i + ε * c' i := by
      intro i
      have h1 : |c' i| ≤ ∑ j, |c' j| := single_le_sum (f := fun j => |c' j|)
        (fun j _ => abs_nonneg _) (mem_univ i)
      have h2 : m ≤ w i := inf'_le _ (mem_univ i)
      have h3 : -(ε * |c' i|) ≤ ε * c' i := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε0.le
      nlinarith
    obtain ⟨s', -, hs'⟩ := exists_splitting_of_comb (v := v) h₀ z (fun i => w i + ε * c' i)
      hzP hpos (by simp [sum_add_distrib, ← mul_sum, hw1, hc'0])
      (fun ω => by simp [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hc'1, hfst])
      (le_refl (Fintype.card ι))
    have := hmax s'
    rw [hs'] at this
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hc'2, hsnd] at this
    linarith
  obtain ⟨s', hK, hs'⟩ := exists_splitting_of_comb (v := v) h₀ z w hzP (fun i => (hw i).le)
    hw1 hfst hcard
  refine ⟨s', hK, by rw [hs', hsnd, hsV], fun s'' => ?_⟩
  rw [hs', hsnd]; exact hmax s''

/-- **An optimal signal with `|Ω|` messages** (KG Proposition 4). -/
theorem exists_optimal_signal_card {v : (Ω → ℝ) → ℝ} (hv : UpperSemicontinuousOn v (beliefs Ω))
    {μ₀ : Ω → ℝ} (h₀ : μ₀ ∈ beliefs Ω) :
    ∃ σ : Signal Ω (Fin (Fintype.card Ω)), signalValue v μ₀ σ = V v μ₀ := by
  obtain ⟨s, hK, hs, -⟩ := exists_optimal_splitting_card hv h₀
  obtain ⟨K, τ, ν, h1, h2, h3, h4⟩ := s
  subst hK
  exact ⟨Splitting.toSignal ⟨_, τ, ν, h1, h2, h3, h4⟩, by rw [Splitting.value_toSignal]; exact hs⟩

/-- **The prosecutor needs only two messages**: an optimal two-message signal
exists, achieving `V = 3/5`. -/
theorem prosecutor_two_messages :
    ∃ σ : Signal (Fin 2) (Fin 2), signalValue convict prior σ = V convict prior ∧
      signalValue convict prior σ = 3 / 5 := by
  obtain ⟨σ, hσ⟩ := exists_optimal_signal_card convict_usc prior_mem
  exact ⟨σ, hσ, hσ.trans prosecutor_V.1⟩

end Persuasion

end Econ
