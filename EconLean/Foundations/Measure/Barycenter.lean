/-
# The barycenter of a convex-valued function (finite dimension)

`Convex.integral_mem` in Mathlib needs the convex set to be closed. In finite
dimension closedness is unnecessary:

* `exists_ne_zero_le_of_notMem`: a point outside a nonempty convex set is weakly
  separated from it by a nonzero linear functional (via the interior when it is
  nonempty, otherwise via a functional constant on the affine span).
* `integral_mem_of_ae_mem`: if `f` takes values in a convex set `S` almost
  everywhere and is integrable for a probability measure, then `∫ f ∈ S`.
  Proof by induction on dimension: if `∫ f ∉ S`, a separating functional is
  almost everywhere equal to its value at `∫ f`, so `f` lives in a hyperplane
  through `∫ f`, of smaller dimension.

Used for Aumann's (1966) purification step (`GE/AumannGivenTypes.lean`).
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace Econ

namespace Barycenter

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Weak separation in finite dimension.** A point outside a nonempty convex
set `S` is weakly separated from it by a nonzero continuous linear functional. -/
theorem exists_ne_zero_le_of_notMem {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty) {c : E}
    (hc : c ∉ S) : ∃ ℓ : StrongDual ℝ E, ℓ ≠ 0 ∧ ∀ x ∈ S, ℓ x ≤ ℓ c := by
  by_cases hint : (interior S).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior
      (fun h => hc (interior_subset h))
    obtain ⟨a, ha⟩ := hint
    refine ⟨f, fun h0 => by simpa [h0] using hf a ha, fun x hx => ?_⟩
    have hcl : x ∈ closure (interior S) := by
      rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩]
      exact subset_closure hx
    have hclosed : IsClosed {y : E | f y ≤ f c} := isClosed_le f.continuous continuous_const
    exact closure_minimal (fun y hy => (hf y hy).le) hclosed hcl
  · have hspan : affineSpan ℝ S ≠ ⊤ := fun h =>
      hint ((hS.interior_nonempty_iff_affineSpan_eq_top).2 h)
    have hdir : (affineSpan ℝ S).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hspan ?_
      obtain ⟨s₀, hs₀⟩ := hne
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨s₀, subset_affineSpan ℝ S hs₀⟩).1 h
    obtain ⟨g, hg0, hgle⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
    set ℓ : StrongDual ℝ E := LinearMap.toContinuousLinearMap g
    have hℓ0 : ℓ ≠ 0 := fun h => hg0 (by ext v; simpa [ℓ] using congrArg (fun m => m v) h)
    obtain ⟨s₀, hs₀⟩ := hne
    have hconst : ∀ x ∈ S, ℓ x = ℓ s₀ := by
      intro x hx
      have hv : x -ᵥ s₀ ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hs₀)
      have := hgle hv
      simp only [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
      simp only [ℓ, LinearMap.coe_toContinuousLinearMap']
      linarith
    rcases le_total (ℓ s₀) (ℓ c) with h | h
    · exact ⟨ℓ, hℓ0, fun x hx => (hconst x hx).trans_le h⟩
    · refine ⟨-ℓ, neg_ne_zero.2 hℓ0, fun x hx => ?_⟩
      simp only [neg_apply, neg_le_neg_iff]
      rw [hconst x hx]; exact h

universe u

/-- Statement of the barycenter theorem in dimension `n`. -/
private theorem integral_mem_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F = n → ∀ {S : Set F}, Convex ℝ S → ∀ {f : Ω → F}, Integrable f μ →
        (∀ᵐ a ∂μ, f a ∈ S) → ∫ a, f a ∂μ ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ _ hn S hS f hf hfS
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  by_contra hc
  set c := ∫ a, f a ∂μ with hcdef
  have hne : S.Nonempty := let ⟨a, ha⟩ := hfS.exists; ⟨f a, ha⟩
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_ne_zero_le_of_notMem hS hne hc
  have h1 : ∀ᵐ a ∂μ, 0 ≤ ℓ c - ℓ (f a) := hfS.mono fun a ha => sub_nonneg.2 (hℓ _ ha)
  have hint : Integrable (fun a => ℓ c - ℓ (f a)) μ :=
    (integrable_const _).sub (ℓ.integrable_comp hf)
  have hzero : ∫ a, (ℓ c - ℓ (f a)) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (ℓ.integrable_comp hf), integral_const,
      ℓ.integral_comp_comm hf]
    simp [hcdef]
  have h2 : ∀ᵐ a ∂μ, ℓ (f a - c) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg_ae h1 hint).1 hzero
    filter_upwards [this] with a ha
    simp only [Pi.zero_apply, sub_eq_zero] at ha
    rw [map_sub, ha, sub_self]
  set V : Submodule ℝ F := LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ) with hV
  have hVlt : Module.finrank ℝ V < n := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (ℓ : F →ₗ[ℝ] ℝ)
    have hr : 0 < Module.finrank ℝ (LinearMap.range (ℓ : F →ₗ[ℝ] ℝ)) := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h
      exact hℓ0 (ContinuousLinearMap.coe_injective h)
    have hk : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) := rfl
    omega
  obtain ⟨W, hW⟩ := V.exists_isCompl
  set Pc : F →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto W hW) with hPc
  set g : Ω → V := fun a => Pc (f a - c) with hgdef
  have hgint : Integrable g μ := Pc.integrable_comp (hf.sub (integrable_const c))
  have hgval : ∀ᵐ a ∂μ, (g a : F) = f a - c := by
    filter_upwards [h2] with a ha
    have hmem : f a - c ∈ V := ha
    simp only [hgdef, hPc, LinearMap.coe_toContinuousLinearMap']
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW ⟨f a - c, hmem⟩)
  set S' : Set V := {v | c + (v : F) ∈ S} with hS'
  have hS'c : Convex ℝ S' := by
    intro x hx y hy a b ha hb hab
    have := hS hx hy ha hb hab
    show c + ((a • x + b • y : V) : F) ∈ S
    convert this using 1
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
    have hc' : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    nth_rewrite 1 [hc']
    abel
  have hgS : ∀ᵐ a ∂μ, g a ∈ S' := by
    filter_upwards [hgval, hfS] with a ha hfa
    show c + (g a : F) ∈ S
    rw [ha, add_sub_cancel]; exact hfa
  have hmem := ih _ hVlt rfl hS'c hgint hgS
  have hg0 : ∫ a, g a ∂μ = 0 := by
    show ∫ a, Pc (f a - c) ∂μ = 0
    have hsub : Integrable (fun a => f a - c) μ := hf.sub (integrable_const c)
    rw [Pc.integral_comp_comm hsub,
      integral_sub hf (integrable_const c), integral_const]
    simp [hcdef]
  rw [hg0] at hmem
  apply hc
  simpa [hS'] using hmem

/-- **The barycenter of a convex-valued function.** In finite dimension, if
`f` takes values in a convex set `S` almost everywhere (no closedness needed),
then its integral against a probability measure lies in `S`. -/
theorem integral_mem_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S : Set F} (hS : Convex ℝ S) {f : Ω → F} (hf : Integrable f μ)
    (hfS : ∀ᵐ a ∂μ, f a ∈ S) : ∫ a, f a ∂μ ∈ S :=
  integral_mem_aux _ rfl hS hf hfS

end Barycenter

end Econ
