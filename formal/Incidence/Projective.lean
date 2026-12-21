module

public import Incidence.Labels
public import Incidence.Rays

/-! # Lines on the nonzero support
A line in the quotient is represented by its full inverse image. -/

@[expose] public section
noncomputable section
namespace Incidence.Labels
open Finset Module Submodule
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Finset E}
    {R i j k l : Space E} {x y : E} {F : Finset (Space E)}

def pts (A : Finset E) (R : Space E) := (A.image (ray R)).erase R

def joins (F : Finset (Space E)) := F.offDiag.image fun z => z.1 ⊔ z.2

def onLine (F : Finset (Space E)) (l : Space E) := F.filter fun i => i ≤ l

theorem mem_pts : i ∈ pts A R ↔ i ≠ R ∧ ∃ x ∈ A, ray R x = i := by
  simp [pts]

theorem nonzero (hi : i ∈ pts A R) : ∃ x ∈ A, x ∉ R ∧ ray R x = i := by
  obtain ⟨ne,x,hx,rfl⟩ := mem_pts.mp hi
  exact ⟨x,hx,mt (ray_eq _ _).mpr ne,rfl⟩

theorem join_ray (R : Space E) (x y : E) :
    ray R x ⊔ ray R y = ray (ray R x) y := by
  unfold ray
  rw [←sup_assoc,sup_eq_left.mpr le_sup_left]

theorem mem_join (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : i ⊔ j ∈ joins F :=
  mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,ne⟩,rfl⟩

theorem get_join (hl : l ∈ joins F) : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ i ⊔ j = l := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hl
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp h
  exact ⟨i,hi,j,hj,ne,rfl⟩

theorem mem_onLine : i ∈ onLine F l ↔ i ∈ F ∧ i ≤ l := mem_filter

theorem on_subset (F : Finset (Space E)) (l : Space E) : onLine F l ⊆ F :=
  filter_subset _ _

theorem pre_pts (A : Finset E) (R : Space E) :
    pre A (ray R) (pts A R) = A.filter fun x => x ∉ R := by
  ext x
  rw [mem_pre,mem_pts,mem_filter]
  exact ⟨fun ⟨hx,ne,_⟩ => ⟨hx,mt (ray_eq _ _).mpr ne⟩,
    fun ⟨hx,no⟩ => ⟨hx,mt (ray_eq _ _).mp no,x,hx,rfl⟩⟩

theorem pre_size (A : Finset E) (R : Space E) :
    size (pre A (ray R) (pts A R)) + size (inside A R) = size A := by
  rw [pre_pts,inside,add_comm]
  unfold size
  exact_mod_cast card_filter_add_card_filter_not (s := A) (fun x => x ∈ R)

variable [FiniteDimensional ℂ E]

theorem pt_dim (hi : i ∈ pts A R) : d i = d R + 1 := by
  obtain ⟨x,_,no,rfl⟩ := nonzero hi
  exact finrank_sup_span_singleton no

theorem line_dim (h : l ∈ joins (pts A R)) : d l = d R + 2 := by
  obtain ⟨i,hi,j,hj,ne,rfl⟩ := get_join h
  have di := pt_dim hi
  have dj := pt_dim hj
  obtain ⟨x,_,_,rfl⟩ := nonzero hi
  obtain ⟨y,_,_,rfl⟩ := nonzero hj
  have no : y ∉ ray R x := by
    intro hy
    exact ne.symm (eq_of_le_of_finrank_le (ray_le le_sup_left hy) (di.trans dj.symm).le)
  rw [join_ray]
  exact (finrank_sup_span_singleton no).trans (congrArg Nat.succ di)

theorem determine (hl : l ∈ joins (pts A R))
    (hi : i ∈ onLine (pts A R) l) (hj : j ∈ onLine (pts A R) l)
    (ne : i ≠ j) : i ⊔ j = l := by
  obtain ⟨hi,il⟩ := mem_onLine.mp hi
  obtain ⟨hj,jl⟩ := mem_onLine.mp hj
  exact eq_of_le_of_finrank_le (sup_le il jl)
    ((line_dim hl).trans (line_dim (mem_join hi hj ne)).symm).le

theorem determined (l : Space E) (hl : l ∈ joins (pts A R))
    (k : Space E) (hk : k ∈ joins (pts A R))
    (i : Space E) (hi : i ∈ onLine (pts A R) l)
    (j : Space E) (hj : j ∈ onLine (pts A R) l)
    (ne : i ≠ j) (ik : i ∈ onLine (pts A R) k)
    (jk : j ∈ onLine (pts A R) k) : l = k :=
  (determine hl hi hj ne).symm.trans (determine hk ik jk ne)

end Incidence.Labels
