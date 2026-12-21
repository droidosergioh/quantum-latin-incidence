module

public import Incidence.Closure
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Contracting a symmetric tensor after a projection -/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule
open scoped TensorProduct
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def sp (S : Finset E) : Space E := Submodule.span ℂ (S : Set E)
def tensorSpace (Q : E →ₗ[ℂ] F) (S : Finset E) : Space (F ⊗[ℂ] F) :=
  Submodule.span ℂ ((fun x => Q x ⊗ₜ[ℂ] Q x) '' (S : Set E))

theorem mem_sp {S : Finset E} {x : E} (h : x ∈ S) : x ∈ sp S := subset_span h

theorem mem_tensor (Q : E →ₗ[ℂ] F) {S : Finset E} {x : E} (h : x ∈ S) :
    Q x ⊗ₜ[ℂ] Q x ∈ tensorSpace Q S := subset_span ⟨x,h,rfl⟩

theorem sp_mono {T S : Finset E} (h : T ⊆ S) : sp T ≤ sp S :=
  span_mono (Finset.coe_subset.mpr h)

theorem tensor_mono (Q : E →ₗ[ℂ] F) {T S : Finset E} (h : T ⊆ S) :
    tensorSpace Q T ≤ tensorSpace Q S :=
  span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem map_dim (Q : E →ₗ[ℂ] F) (W : Space E) [FiniteDimensional ℂ E] :
    d (W.map Q) + d (W ⊓ Q.ker) = d W := by
  have he := (equivMapOfInjective W.subtype W.subtype_injective
    (Q.ker.comap W.subtype)).finrank_eq
  rw [map_comap_subtype] at he
  have h := (Q.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, he] at h
  exact h

theorem descend (W : Space E) (Q : E →ₗ[ℂ] F) (f : E →ₗ[ℂ] ℂ)
    (h : W ⊓ Q.ker ≤ f.ker) :
    ∃ g : F →ₗ[ℂ] ℂ, ∀ x ∈ W, g (Q x) = f x := by
  let L := Q.comp W.subtype
  let φ := f.comp W.subtype
  have hker : L.ker ≤ φ.ker := fun x hx => h (show x.val ∈ W ⊓ Q.ker from ⟨x.property,hx⟩)
  let A := L.ker.liftQ φ hker
  let B := A.comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := B.exists_extend
  refine ⟨g,fun x hx => ?_⟩
  let z : W := ⟨x,hx⟩
  have hmem : L z ∈ L.range := ⟨z,rfl⟩
  change (g.comp L.range.subtype) ⟨L z,hmem⟩ = φ z
  rw [hg]
  change A (L.quotKerEquivRange.symm ⟨L z,hmem⟩) = φ z
  rw [LinearMap.quotKerEquivRange_symm_apply_image, mkQ_apply]
  exact liftQ_apply _ _ _

/-- U is discarded and T retained. A cut whose functional kills the
kernel inside the current span recovers the full projected span of U. -/
theorem tensor_drop [FiniteDimensional ℂ F] (Q : E →ₗ[ℂ] F)
    {T U S : Finset E} (ht : T ⊆ S) (hu : U ⊆ S)
    (f : E →ₗ[ℂ] ℂ) (hk : sp S ⊓ Q.ker ≤ f.ker)
    (hzero : ∀ x ∈ T, f x = 0) (hne : ∀ x ∈ U, f x ≠ 0) :
    d ((sp U).map Q) + d (tensorSpace Q T) ≤ d (tensorSpace Q S) := by
  obtain ⟨g,hg⟩ := descend _ _ _ hk
  let L : (F ⊗[ℂ] F) →ₗ[ℂ] F := TensorProduct.lift ((LinearMap.lsmul ℂ F).comp g)
  have heval (x : E) (hx : x ∈ S) : L (Q x ⊗ₜ[ℂ] Q x) = f x • Q x := by
    change TensorProduct.lift _ _ = _
    rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, hg x (mem_sp hx)]
  have hinc : (sp U).map Q ≤ (tensorSpace Q S).map L := by
    rw [map_le_iff_le_comap]
    apply span_le.mpr
    intro x hx
    change Q x ∈ (tensorSpace Q S).map L
    apply ((Submodule.smul_mem_iff _ (hne x hx))).mp
    rw [← heval x (hu hx)]
    exact mem_map_of_mem (mem_tensor Q (hu hx))
  have hker : tensorSpace Q T ≤ L.ker := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, heval x (ht hx), hzero x hx, zero_smul]
  rw [← map_dim L (tensorSpace Q S)]
  exact Nat.add_le_add (finrank_mono hinc) (finrank_mono (le_inf (tensor_mono Q ht) hker))

end Incidence
