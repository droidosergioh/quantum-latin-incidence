module

public import Incidence.OffDiagonal

/-! # Marking just two points
Cap weights separately for each line. Only off-diagonal terms are
used to compare the line to the common global energy. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Finset
open scoped Classical

variable {ι E : Type*} {A I J H : Finset ι} {w : ι → ℝ} {a s t : ℝ}

structure Mark (w : ι → ℝ) (J H : Finset ι) : Prop where
  sub : H ⊆ J
  size : H.card ≤ 2
  full : (J \ H).Nonempty → H.card = 2
  larger : ∀ i ∈ J \ H, ∀ j ∈ H, w i ≤ w j

theorem mark_exists (J : Finset ι) (w : ι → ℝ) : ∃ H, Mark w J H := by
  by_cases sm : J.card ≤ 2
  · exact ⟨J,Subset.rfl,sm,by simp,by simp⟩
  have pos : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,top⟩ := J.exists_max_image w pos
  have non : (J.erase i).Nonempty := by
    rw [←card_pos,card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,next⟩ := (J.erase i).exists_max_image w non
  have ne := (mem_erase.mp hj).1
  have sub : ({i,j} : Finset ι) ⊆ J := by
    exact insert_subset hi (singleton_subset_iff.mpr (mem_erase.mp hj).2)
  have size : ({i,j} : Finset ι).card = 2 := by simp [ne.symm]
  refine ⟨{i,j},sub,size.le,fun _ => size,?_⟩
  intro k hk z hz
  obtain ⟨kJ,no⟩ := mem_sdiff.mp hk
  rcases mem_insert.mp hz with rfl|e
  · exact top k kJ
  · rw [mem_singleton.mp e]
    exact next k (mem_erase.mpr ⟨fun eq => no (mem_insert.mpr (Or.inl eq)),kJ⟩)

def mark (w : ι → ℝ) (J : Finset ι) := (mark_exists J w).choose

theorem marking (w : ι → ℝ) (J : Finset ι) : Mark w J (mark w J) :=
  (mark_exists J w).choose_spec

theorem Mark.cap_sum (m : Mark w J H) (dis : Disjoint I J)
    (order : ∀ i ∈ I, ∀ j ∈ J, w i ≤ w j)
    (non : (J \ H).Nonempty) {k : ι} (hk : k ∈ J \ H)
    (maxi : ∀ i ∈ J \ H, w i ≤ w k) :
    ∑ i ∈ I ∪ J, min (w i) (w k) =
      (∑ i ∈ I, w i) + (∑ i ∈ J \ H, w i) + 2*w k := by
  have eI : ∑ i ∈ I, min (w i) (w k) = ∑ i ∈ I, w i :=
    sum_congr rfl fun i hi => min_eq_left (order i hi k (mem_sdiff.mp hk).1)
  have eJ : ∑ i ∈ J \ H, min (w i) (w k) = ∑ i ∈ J \ H, w i :=
    sum_congr rfl fun i hi => min_eq_left (maxi i hi)
  have eH : ∑ i ∈ H, min (w i) (w k) = ∑ _i ∈ H, w k :=
    sum_congr rfl fun i hi => min_eq_right (m.larger k hk i hi)
  rw [sum_union dis,eI,←sum_sdiff m.sub,eJ,eH,sum_const,m.full non,nsmul_eq_mul]
  push_cast
  ring

theorem cap_arithmetic (pos : 0 ≤ a) (low : a ≤ t) :
    s*t ≤ (s+t+2*a)^2/3 - a*(s+t+2*a) := by
  have eq : (s+t+2*a)^2/3 - a*(s+t+2*a) - s*t =
      ((s-(t-a)/2)^2 + (3/4)*(t-a)^2 + 3*a*(t-a))/3 := by ring
  rw [←sub_nonneg,eq]
  have z := sub_nonneg.mpr low
  positivity

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

theorem Mark.bound (m : Mark w J H) (dis : Disjoint I J)
    (order : ∀ i ∈ I, ∀ j ∈ J, w i ≤ w j)
    (on : ∀ i ∈ I ∪ J, ‖v i‖ = 1) (low : rankOf v (I ∪ J) ≤ 3)
    (weights : ∀ i ∈ I ∪ J, 0 ≤ w i) :
    (∑ i ∈ I, w i) * (∑ i ∈ J \ H, w i) ≤ off (I ∪ J) v w := by
  rcases (J \ H).eq_empty_or_nonempty with none|non
  · rw [none,sum_empty,mul_zero]
    exact off_nonneg v weights
  obtain ⟨k,hk,maxi⟩ := (J \ H).exists_max_image w non
  have pos := weights k (mem_union_right _ (mem_sdiff.mp hk).1)
  have lower : w k ≤ ∑ i ∈ J \ H, w i :=
    single_le_sum (f := w) (fun i hi => weights _ (mem_union_right _ (mem_sdiff.mp hi).1)) hk
  have z := local_lower (c := fun i => min (w i) (w k)) (a := w k) on low
    (fun i hi => le_min (weights _ hi) pos) (fun _ _ => min_le_left _ _)
    (fun _ _ => min_le_right _ _)
  rw [m.cap_sum dis order non hk maxi] at z
  exact (cap_arithmetic pos lower).trans z

end Incidence.Balance
