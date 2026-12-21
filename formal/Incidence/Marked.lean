module

public import Incidence.Projective
public import Incidence.Lines

/-! # The short list for a pivot outside the zero fibre
Each omitted label in J contributes to just the rectangle on its
own line. The zero fibre is a separate choice, never a marked point. -/

@[expose] public section
noncomputable section
namespace Incidence.Labels
open Finset Balance
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Finset E}
    {R : Space E} {x y : E} {I J : Finset (Space E)} {w : Space E → ℝ} {M a : ℝ}

def marked (F J : Finset (Space E)) (w : Space E → ℝ) (l : Space E) :=
  mark w (onLine F l ∩ J)

def miss (A : Finset E) (R : Space E) (I J : Finset (Space E))
    (w : Space E → ℝ) (x : E) :=
  (A \ pre A (ray R) I).filter fun y =>
    ray R y ∈ J ∧ ray R y ∉ marked (pts A R) J w (ray (ray R x) y)

theorem marked_list (cover : I ∪ J = pts A R)
    (hy : y ∈ (A \ pre A (ray R) I) \ miss A R I J w x) :
    ray R y ∈ insert R (marked (pts A R) J w (ray (ray R x) y)) := by
  obtain ⟨yr,no⟩ := mem_sdiff.mp hy
  obtain ⟨ya,out⟩ := mem_sdiff.mp yr
  by_cases zero : ray R y = R
  · exact mem_insert.mpr (.inl zero)
  have sup : ray R y ∈ I ∪ J := cover.symm ▸ (mem_pts.mpr ⟨zero,y,ya,rfl⟩)
  have jj := (mem_union.mp sup).resolve_left (fun hi => out (mem_pre.mpr ⟨ya,hi⟩))
  exact mem_insert_of_mem (by_contra fun hm => no (mem_filter.mpr ⟨yr,jj,hm⟩))

theorem conditional_loss (cover : I ∪ J = pts A R) (w : Space E → ℝ) (x : E) :
    Info.raw A (ray R) - Info.raw A (ray (ray R x)) ≤
      Info.raw (pre A (ray R) I) (ray R) - Info.raw (pre A (ray R) I) (ray (ray R x)) +
      size A * Real.log 12 + size (miss A R I J w x) * Real.log (size A) := by
  refine Info.two_flags (pre_sub _ _ _) (filter_subset _ _) ?_
  intro z _
  have sub : (Info.part ((A \ pre A (ray R) I) \ miss A R I J w x)
      (ray (ray R x)) z).image (ray R) ⊆
      insert R (marked (pts A R) J w (ray (ray R x) z)) := by
    refine image_subset_iff.mpr fun y hy => ?_
    have e := mem_filter.mp hy
    rw [←e.2]
    exact marked_list cover e.1
  refine (size_mono sub).trans ?_
  have h := (card_insert_le R (marked (pts A R) J w (ray (ray R x) z))).trans
    (Nat.succ_le_succ (marking w _).size)
  unfold size
  exact_mod_cast h

def rectangle (A : Finset E) (R : Space E) (I J : Finset (Space E))
    (w : Space E → ℝ) (l : Space E) :=
  pre A (ray R) (onLine (pts A R) l ∩ I) ×ˢ
  pre A (ray R) ((onLine (pts A R) l ∩ J) \ marked (pts A R) J w l)

theorem in_rectangle (cover : I ∪ J = pts A R) (dis : Disjoint I J)
    (hx : x ∈ pre A (ray R) I) (hy : y ∈ miss A R I J w x) :
    (x,y) ∈ (joins (pts A R)).biUnion (rectangle A R I J w) := by
  obtain ⟨xa,xi⟩ := mem_pre.mp hx
  obtain ⟨ys,yj,no⟩ := mem_filter.mp hy
  have xs : ray R x ∈ pts A R := cover ▸ mem_union_left J xi
  have yt : ray R y ∈ pts A R := cover ▸ mem_union_right I yj
  have ne : ray R x ≠ ray R y := fun e => disjoint_left.mp dis xi (e.symm ▸ yj)
  have h := mem_join xs yt ne
  rw [←join_ray] at no
  exact mem_biUnion.mpr ⟨_,h,mem_product.mpr ⟨mem_pre.mpr
    ⟨xa,mem_inter.mpr ⟨mem_onLine.mpr ⟨xs,le_sup_left⟩,xi⟩⟩,mem_pre.mpr
    ⟨(mem_sdiff.mp ys).1,mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨mem_onLine.mpr ⟨yt,le_sup_right⟩,yj⟩,no⟩⟩⟩⟩

theorem rectangles (cover : I ∪ J = pts A R) (dis : Disjoint I J) (w : Space E → ℝ) :
    ∑ x ∈ pre A (ray R) I, size (miss A R I J w x) ≤
      ∑ l ∈ joins (pts A R), size (rectangle A R I J w l) := by
  let Q := fun x => (miss A R I J w x).image (fun y => (x,y))
  have sub : (pre A (ray R) I).biUnion Q ⊆
      (joins (pts A R)).biUnion (rectangle A R I J w) := by
    intro z hz
    obtain ⟨x,hx,t⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    exact in_rectangle cover dis hx hy
  have sep : (pre A (ray R) I : Set E).PairwiseDisjoint Q := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun z u v => ne ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨j,_,e⟩ := mem_image.mp v
    exact (congrArg Prod.fst e).symm
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_biUnion sep] at h
  have qq : ∀ x, (Q x).card = (miss A R I J w x).card :=
    fun x => card_image_of_injective _ (fun i j e => congrArg Prod.snd e)
  simp_rw [qq] at h
  unfold size
  exact_mod_cast h

theorem area (m : 0 < M) (I J : Finset (Space E)) (l : Space E) :
    size (rectangle A R I J (weight A (ray R) M) l) =
      cross (weight A (ray R) M) I J (onLine (pts A R) l) * M^2 := by
  unfold rectangle marked cross
  rw [total_weight,total_weight]
  unfold size
  rw [card_product,Nat.cast_mul]
  field_simp
  rfl

theorem missed_pairs (cover : I ∪ J = pts A R) (dis : Disjoint I J) (m : 0 < M)
    (lines : ∑ l ∈ joins (pts A R),
      cross (weight A (ray R) M) I J (onLine (pts A R) l) ≤ a) :
    ∑ x ∈ pre A (ray R) I, size (miss A R I J (weight A (ray R) M) x) ≤ a*M^2 := by
  refine (rectangles cover dis _).trans ?_
  simp_rw [area m]
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right lines (sq_nonneg _)

end Incidence.Labels
