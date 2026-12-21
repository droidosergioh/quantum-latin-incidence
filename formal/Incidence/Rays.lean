module

public import Incidence.Joint

/-! # Projective fibres
Use R ⊔ ℂ∙x to record the ray of x modulo R. The value R records
the exceptional (zero) image. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {R S T : Space E} {x y : E}

def ray (R : Space E) (x : E) := R ⊔ ℂ ∙ x

theorem mem_ray (R : Space E) (x : E) : x ∈ ray R x :=
  mem_sup_right (mem_span_singleton_self x)

theorem ray_eq (R : Space E) (x : E) : ray R x = R ↔ x ∈ R := by
  rw [ray,sup_eq_left,span_singleton_le_iff_mem]

theorem ray_le (sub : R ≤ S) (hx : x ∈ S) : ray R x ≤ S :=
  sup_le sub ((span_singleton_le_iff_mem _ _).mpr hx)

theorem ray_refine (sub : R ≤ S) (eq : ray R x = ray R y) : ray S x = ray S y := by
  have e := congrArg (fun V => S ⊔ V) eq
  simpa only [ray,←sup_assoc,sup_eq_left.mpr sub] using e

theorem ray_mem_of_eq (eq : ray R x = ray R y) : x ∈ ray R y :=
  eq ▸ mem_ray R x

theorem ray_lift (a : x ∈ ray R y) : ∃ t : ℂ, x - t • y ∈ R := by
  obtain ⟨r,hr,v,hv,h⟩ := Submodule.mem_sup.mp a
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨t,by rwa [← h,add_sub_cancel_right]⟩

theorem ray_recover (outside : y ∉ R ⊔ S)
    (a : x ∈ ray R y) (b : x ∈ ray S y) :
    x ∈ ray (R ⊓ S) y := by
  obtain ⟨c,hc⟩ := ray_lift a
  obtain ⟨e,he⟩ := ray_lift b
  have z : (e-c) • y ∈ R ⊔ S := by
    rw [sub_smul,show e • y - c • y = (x-c • y)-(x-e • y) by abel]
    exact (R ⊔ S).sub_mem (mem_sup_left hc) (mem_sup_right he)
  have eq : e = c := by
    by_contra ne
    exact outside (((R ⊔ S).smul_mem_iff (sub_ne_zero.mpr ne)).mp z)
  subst e
  exact mem_sup.mpr ⟨_,⟨hc,he⟩,_,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩

theorem ray_inter (outside : y ∉ R ⊔ S)
    (a : ray R x = ray R y) (b : ray S x = ray S y) :
    ray (R ⊓ S) x = ray (R ⊓ S) y := by
  have no : x ∉ R ⊔ S := by
    intro inside
    have e := ray_refine (le_sup_left (a := R) (b := S)) a
    exact outside ((ray_eq _ _).mp (e.symm.trans ((ray_eq _ _).mpr inside)))
  exact le_antisymm (ray_le le_sup_left
    (ray_recover outside (ray_mem_of_eq a) (ray_mem_of_eq b)))
    (ray_le le_sup_left (ray_recover no (ray_mem_of_eq a.symm) (ray_mem_of_eq b.symm)))

def entropy (p : ℝ) (A : Finset E) (R : Space E) := Info.H p A (ray R)
def inside (A : Finset E) (R : Space E) := A.filter fun x => x ∈ R

theorem entropy_nonneg {p : ℝ} (a : 1 < p) (A : Finset E) (R : Space E) :
    0 ≤ entropy p A R := Info.H_nonneg a _ _

theorem entropy_mono {p : ℝ} (a : 1 < p) (A : Finset E) (sub : R ≤ S) :
    entropy p A S ≤ entropy p A R :=
  Info.H_decreasing a (fun _ _ _ _ h => ray_refine sub h)

theorem entropy_finite (p : ℝ) (A : Finset E) : (Set.range (entropy p A)).Finite := by
  let vals := fun R : Space E => fun x : {x // x ∈ A} =>
    (⟨(Info.part A (ray R) x).card, Nat.lt_succ_iff.mpr (card_filter_le _ _)⟩ : Fin (A.card+1))
  let table := fun t : {x // x ∈ A} → Fin (A.card+1) =>
    (∑ x ∈ A.attach, (Real.log (size A) - Real.log ((t x).val : ℝ))) / (size A * Real.log p)
  apply (Set.finite_range table).subset
  rintro _ ⟨R,rfl⟩
  refine ⟨vals R,?_⟩
  unfold table entropy Info.H Info.raw
  change (∑ x ∈ A.attach, (Real.log (size A) - Real.log (Info.mult A (ray R) x))) /
    (size A * Real.log p) = _
  rw [sum_attach A (fun x => Real.log (size A) - Real.log (Info.mult A (ray R) x))]

end Incidence
