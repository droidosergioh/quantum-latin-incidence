module

public import Incidence.Restriction

/-! # The uniform incidence inequality for orthogonal pairs
We implement the conjugate representation y ↦ ⟪y,·⟫ in the
algebraic dual, and restrict these functionals to the left span. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module Filter
open scoped Classical InnerProductSpace
universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X B : Finset E}
    {γ δ c η p : ℝ}

def perpendicular (X B : Finset E) :=
  ∑ y ∈ B, size (X.filter fun x => ⟪x,y⟫_ℂ = 0)

def covectors (B : Finset E) : Finset (Dual ℂ E) := B.image (innerₛₗ ℂ)

theorem covector_injective : Function.Injective (innerₛₗ ℂ (E := E)) := by
  intro x y he
  have t := DFunLike.congr_fun he (x-y)
  rw [innerₛₗ_apply_apply,innerₛₗ_apply_apply] at t
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by
    rw [inner_sub_left,t,sub_self]))

theorem covector_size (B : Finset E) : size (covectors B) = size B :=
  image_size covector_injective _

theorem covector_deg (X : Finset E) (y : E) :
    deg (sp X).dualRestrict (restrict X) (innerₛₗ ℂ y) =
      size (X.filter fun x => ⟪x,y⟫_ℂ = 0) := by
  let S := inside (restrict X) (kernels (sp X).dualRestrict (innerₛₗ ℂ y))
  have eq : S.image (sp X).subtype = X.filter fun x => ⟪x,y⟫_ℂ = 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨h,i⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_restrict.mp h,inner_eq_zero_symm.mp
        (show ⟪y,z.val⟫_ℂ = 0 from i)⟩
    intro hx
    obtain ⟨h,i⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x,mem_sp h⟩,mem_filter.mpr
      ⟨mem_restrict.mpr h,inner_eq_zero_symm.mp i⟩,rfl⟩
  exact (image_size (sp X).subtype_injective S).symm.trans (congrArg size eq)

theorem covector_edges (X B : Finset E) :
    edges (sp X).dualRestrict (restrict X) (covectors B) = perpendicular X B := by
  rw [edges,covectors,sum_image covector_injective.injOn]
  exact sum_congr rfl fun y _ => covector_deg X y

theorem covector_inter (X B : Finset E) :
    sp (covectors B) ⊓ (sp X).dualRestrict.ker =
      (sp B ⊓ (sp X)ᗮ).map (innerₛₗ ℂ) := by
  have map : (sp B).map (innerₛₗ ℂ) = sp (covectors B) := by
    rw [sp,Submodule.map_span,covectors,sp,coe_image]
  ext f
  constructor
  · intro h
    obtain ⟨hb,hk⟩ := mem_inf.mp h
    rw [←map] at hb
    obtain ⟨y,hy,rfl⟩ := hb
    refine ⟨y,mem_inf.mpr ⟨hy,(mem_orthogonal' _ _).mpr ?_⟩,rfl⟩
    intro x hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hk) ⟨x,hx⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨hb,hk⟩ := mem_inf.mp hy
  rw [←map]
  refine mem_inf.mpr ⟨mem_map_of_mem hb,LinearMap.mem_ker.mpr ?_⟩
  ext x
  exact (mem_orthogonal' _ _).mp hk x x.property

theorem covector_kernel [FiniteDimensional ℂ E] (X B : Finset E) :
    defect (sp X).dualRestrict (covectors B) = d (sp B ⊓ (sp X)ᗮ) := by
  rw [defect,covector_inter]
  exact (star_dim (equivMapOfInjective _ covector_injective _)).symm

/-- Finite uniform form of the geometric statement for actual
orthogonality. One nonzero representative per ray is sufficient.
Only the left set needs the hyperplane cuts and sparsity. -/
theorem orthogonal_incidence (hd : 0 < δ) (hg : 8*δ < γ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in atTop,
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (X B : Finset V), X.Nonempty → B.Nonempty → Mass p X → Mass p B →
    Hyperplanes p X → SparseSpan p η X →
    (γ-η)*p ≤ logp p (size X) → logp p (size X) ≤ (γ+η)*p →
    (γ-η)*p ≤ logp p (size B) → r (sp X) + r (sp B ⊓ (sp X)ᗮ) ≤ (γ+δ)*p →
    perpendicular X B < c/p * size X * size B := by
  obtain ⟨η,s,ev⟩ := incidence_theorem.{u,u} hd hg hc
  refine ⟨η,s,?_⟩
  filter_upwards [ev,eventually_gt_atTop (1:ℝ)] with p ready hp
  intro V _ _ _ X B x y left right cuts thin low high many dim
  have live : (restrict X).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (show 0 < size (restrict X) by rw [restrict_size]; exact size_pos x))
  have other : (covectors B).Nonempty := y.image _
  have g := ready (sp X).dualRestrict (restrict X) (covectors B) live other
    left.restrict (right.image covector_injective hp) cuts.restrict thin.restrict
  rw [covector_edges,restrict_size,covector_size,covector_kernel] at g
  exact g low high many dim

end Incidence
