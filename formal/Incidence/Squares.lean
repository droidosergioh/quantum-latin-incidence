module

public import Incidence.Marked
public import Incidence.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Symmetric squares on quotient rays
All lifts of a projected label yield proportional tensors. On
a projective line the squares are in the span of three explicit
tensors, including a single symmetrised cross term. -/

@[expose] public section
noncomputable section
namespace Incidence.Labels
open Finset Submodule Module Balance TensorProduct
open scoped Classical TensorProduct

variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    {A : Finset E} {R i l : Space E} {F : Finset (Space E)} {x y z : E}

def square (u : V) := u ⊗ₜ[ℂ] u

theorem square_ne_zero {u : V} (ne : u ≠ 0) : square u ≠ 0 := by
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  let L : (V ⊗[ℂ] V) →ₗ[ℂ] V := TensorProduct.lift ((LinearMap.lsmul ℂ V).comp f)
  have e : L (square u) = u := by
    change TensorProduct.lift _ _ = _
    rw [square,TensorProduct.lift.tmul,LinearMap.comp_apply,LinearMap.lsmul_apply,h,one_smul]
  intro zero
  rw [zero,map_zero] at e
  exact ne e.symm

def three (u v : V) : Finset (V ⊗[ℂ] V) :=
  {square u,(u ⊗ₜ[ℂ] v)+(v ⊗ₜ[ℂ] u),square v}

theorem three_dim (u v : V) : d (sp (three u v)) ≤ 3 := by
  refine (finrank_span_finset_le_card (R := ℂ) (three u v)).trans ?_
  unfold three
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le _ _).trans (by simp)

theorem square_add (a b : ℂ) (u v : V) :
    square (a • u + b • v) ∈ sp (three u v) := by
  have h : square (a • u + b • v) =
      (a*a) • square u + (a*b) • ((u ⊗ₜ[ℂ] v) + (v ⊗ₜ[ℂ] u)) + (b*b) • square v := by
    simp only [square,add_tmul,tmul_add,←smul_tmul',tmul_smul,smul_smul,smul_add]
    rw [mul_comm b a]
    abel
  rw [h]
  exact add_mem (add_mem (smul_mem _ _ (mem_sp (by simp [three])))
    (smul_mem _ _ (mem_sp (by simp [three])))) (smul_mem _ _ (mem_sp (by simp [three])))

def rep (A : Finset E) (R i : Space E) : E :=
  if h : i ∈ pts A R then (nonzero h).choose else 0

def quad (A : Finset E) (R i : Space E) :=
  square (R.mkQ (rep A R i))

theorem rep_spec (hi : i ∈ pts A R) :
    rep A R i ∈ A ∧ rep A R i ∉ R ∧ ray R (rep A R i) = i := by
  rw [rep,dite_eq_left hi]
  exact (nonzero hi).choose_spec

theorem quad_live (hi : i ∈ pts A R) : quad A R i ≠ 0 := by
  apply square_ne_zero
  exact fun h => (rep_spec hi).2.1 ((Quotient.mk_eq_zero R).mp h)

theorem quotient_lift (hy : y ∈ ray R x) : ∃ t : ℂ, R.mkQ y = t • R.mkQ x := by
  obtain ⟨t,h⟩ := ray_lift hy
  have z : R.mkQ (y - t • x) = 0 := (Quotient.mk_eq_zero R).mpr h
  rw [map_sub,map_smul,sub_eq_zero] at z
  exact ⟨t,z⟩

theorem lifted_span (sub : F ⊆ pts A R) :
    tensorSpace R.mkQ (pre A (ray R) F) ≤
      Submodule.span ℂ (quad A R '' (F : Set (Space E))) := by
  refine span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have hi := (mem_pre.mp hx).2
  obtain ⟨t,e⟩ := quotient_lift ((rep_spec (sub hi)).2.2.symm ▸ mem_ray R x :
    x ∈ ray R (rep A R (ray R x)))
  have h : quad A R (ray R x) ∈ Submodule.span ℂ (quad A R '' (F : Set (Space E))) :=
    subset_span ⟨_,hi,rfl⟩
  change R.mkQ x ⊗ₜ[ℂ] R.mkQ x ∈ _
  rw [e,←smul_tmul',tmul_smul]
  exact smul_mem _ _ (smul_mem _ _ h)

theorem lifted_line (hy : y ∈ ray (ray R x) z) :
    ∃ a b : ℂ, R.mkQ y = a • R.mkQ x + b • R.mkQ z := by
  obtain ⟨b,h⟩ := ray_lift hy
  obtain ⟨a,e⟩ := quotient_lift h
  rw [map_sub,map_smul,sub_eq_iff_eq_add] at e
  exact ⟨a,b,e⟩

variable [FiniteDimensional ℂ E]

theorem projected_dim (sub : F ⊆ pts A R) :
    d (tensorSpace R.mkQ (pre A (ray R) F)) ≤ rankOf (quad A R) F :=
  Submodule.finrank_mono (lifted_span sub)

theorem lifted_three (hl : l ∈ joins (pts A R)) :
    rankOf (quad A R) (onLine (pts A R) l) ≤ 3 := by
  obtain ⟨i,hi,j,hj,_,rfl⟩ := get_join hl
  obtain ⟨x,_,_,rfl⟩ := nonzero hi
  obtain ⟨y,_,_,rfl⟩ := nonzero hj
  refine le_trans (Submodule.finrank_mono ?_) (three_dim (R.mkQ x) (R.mkQ y))
  refine span_le.mpr ?_
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨hk,sub⟩ := mem_onLine.mp hk
  have h := mem_ray R (rep A R k)
  rw [(rep_spec hk).2.2] at h
  have e := sub h
  rw [join_ray] at e
  obtain ⟨a,b,eq⟩ := lifted_line e
  change square (R.mkQ (rep A R k)) ∈ _
  rw [eq]
  exact square_add a b _ _

end Incidence.Labels
