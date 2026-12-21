module

public import Incidence.Incidences
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! # Restricting the first family to its own span
In particular every subspace in the sparsity assumption is
measured with respect to the span of the left family. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module
open scoped Classical

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {p η : ℝ} {X : Finset E}

def restrict (X : Finset E) : Finset (sp X) := X.subtype fun x => x ∈ sp X

def SparseSpan (p η : ℝ) (X : Finset E) :=
  ∀ S : Space E, S ≤ sp X → r S + (η/2)*p ≤ r (sp X) →
    size (inside X S) ≤ 1/p^3*size X

theorem mem_restrict {x : sp X} : x ∈ restrict X ↔ x.val ∈ X := mem_subtype

theorem image_restrict (X : Finset E) : (restrict X).image (sp X).subtype = X := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mem_restrict.mp hy
  intro hx
  exact ⟨⟨x,mem_sp hx⟩,mem_restrict.mpr hx,rfl⟩

theorem image_size {α β : Type*} {f : α → β} (inj : Function.Injective f) (S : Finset α) :
    size (S.image f) = size S := congrArg Nat.cast (card_image_of_injective S inj)

theorem restrict_size (X : Finset E) : size (restrict X) = size X := by
  rw [← image_size (sp X).subtype_injective (restrict X),image_restrict]

theorem restrict_inside (X : Finset E) (S : Space (sp X)) :
    size (inside (restrict X) S) ≤ size (inside X (S.map (sp X).subtype)) := by
  rw [←image_size (sp X).subtype_injective (inside (restrict X) S)]
  apply size_mono
  refine image_subset_iff.mpr fun x hx => ?_
  obtain ⟨h,i⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_restrict.mp h,mem_map_of_mem i⟩

theorem restrict_dim (X : Finset E) (S : Space (sp X)) :
    d (S.map (sp X).subtype) = d S :=
  (equivMapOfInjective _ (sp X).subtype_injective S).finrank_eq.symm

theorem Mass.restrict (mass : Mass p X) : Mass p (Incidence.restrict X) := by
  intro S
  refine (restrict_inside X S).trans ?_
  have h := mass (S.map (sp X).subtype)
  unfold r at *
  rwa [restrict_dim] at h

theorem SparseSpan.restrict (sm : SparseSpan p η X) : Thin p η (Incidence.restrict X) := by
  intro S hs
  rw [restrict_size]
  refine (restrict_inside X S).trans (sm _ ?_ ?_)
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · unfold r
    rw [restrict_dim]
    exact hs

theorem Hyperplanes.restrict (cuts : Hyperplanes p X) :
    Hyperplanes p (Incidence.restrict X) := by
  intro C sub pos
  have inc : C.image (sp X).subtype ⊆ X :=
    image_subset_iff.mpr fun _ hy => mem_restrict.mp (sub hy)
  have qc := card_image_of_injective C (sp X).subtype_injective
  obtain ⟨f,⟨x,hx,ne⟩,h⟩ := cuts _ inc (by omega)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine ⟨f.domRestrict (sp X),⟨y,hy,ne⟩,?_⟩
  have eq : ((C.image (sp X).subtype).filter fun z => f z = 0) =
      (C.filter fun z => f.domRestrict (sp X) z = 0).image (sp X).subtype := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hw,e⟩,rfl⟩
    intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  rw [eq,image_size (sp X).subtype_injective,image_size (sp X).subtype_injective] at h
  exact h

theorem star_dim_le [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : E ≃ₗ⋆[ℂ] F) : finrank ℂ E ≤ finrank ℂ F := by
  let f := e.toLinearMap
  have cmp := (finBasis ℂ E).linearIndependent.map_of_surjective_injective
    (starRingEnd ℂ) f.toAddMonoidHom (fun z => ⟨star z,star_star z⟩)
    (fun x hx => e.map_eq_zero_iff.mp hx) (fun c x => f.map_smulₛₗ c x)
  simpa only [Fintype.card_fin] using cmp.fintype_card_le_finrank

theorem star_dim [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : E ≃ₗ⋆[ℂ] F) : finrank ℂ E = finrank ℂ F :=
  le_antisymm (star_dim_le e) (star_dim_le e.symm)

theorem Mass.image [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E →ₗ⋆[ℂ] F} (inj : Function.Injective f) (hp : 1 < p) (mass : Mass p X) :
    Mass p (X.image f) := by
  intro S
  have e : inside (X.image f) S = (inside X (S.comap f)).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,h⟩,rfl⟩
    intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  rw [e,image_size inj]
  have sub : d (S.comap f) ≤ d S :=
    (star_dim (equivMapOfInjective _ inj (S.comap f))).trans_le
      (Submodule.finrank_mono (map_comap_le _ _))
  exact (mass _).trans (mul_le_mul (Nat.cast_le.mpr sub)
    (pow_le_pow_right₀ hp.le (Nat.sub_le_sub_right sub _)) (pow_nonneg (one_pos.trans hp).le _)
    (Nat.cast_nonneg _))

end Incidence
