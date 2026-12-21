module

public import Incidence.Conditional

/-! # Choosing the lightest labels
We select entire fibres. Ties are arbitrary. A largest admissible
initial segment gains the required mass before twice the target. -/

@[expose] public section
noncomputable section
namespace Incidence.Labels
open Finset
open scoped Classical

variable {X Y : Type*} {A : Finset X} {f : X → Y} {F I J : Finset Y} {t M : ℝ}

def pre (A : Finset X) (f : X → Y) (F : Finset Y) := A.filter fun x => f x ∈ F
def count (A : Finset X) (f : X → Y) (i : Y) := size (A.filter fun x => f x = i)
def weight (A : Finset X) (f : X → Y) (M : ℝ) (i : Y) := count A f i / M

theorem mem_pre {x : X} : x ∈ pre A f F ↔ x ∈ A ∧ f x ∈ F := mem_filter

theorem pre_sub (A : Finset X) (f : X → Y) (F : Finset Y) : pre A f F ⊆ A :=
  filter_subset _ _

theorem total (A : Finset X) (f : X → Y) (F : Finset Y) :
    ∑ i ∈ F, count A f i = size (pre A f F) := by
  unfold pre count size
  exact_mod_cast sum_card_fiberwise_eq_card_filter A F f

theorem total_weight (A : Finset X) (f : X → Y) (F : Finset Y) (M : ℝ) :
    ∑ i ∈ F, weight A f M i = size (pre A f F) / M := by
  unfold weight
  rw [←sum_div,total]

theorem initial {w : Y → ℝ} (t0 : 0 ≤ t) (big : t ≤ ∑ i ∈ F, w i)
    (atom : ∀ i ∈ F, w i ≤ t) :
    ∃ I ⊆ F, t ≤ ∑ i ∈ I, w i ∧ ∑ i ∈ I, w i ≤ 2*t ∧
      ∀ i ∈ I, ∀ j ∈ F \ I, w i ≤ w j := by
  let allowed := F.powerset.filter fun S =>
    ∑ i ∈ S, w i ≤ 2*t ∧ ∀ i ∈ S, ∀ j ∈ F \ S, w i ≤ w j
  have some : ∅ ∈ allowed := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [t0]⟩
  obtain ⟨I,hI,best⟩ := exists_max_image allowed card ⟨_,some⟩
  obtain ⟨sub,cap,order⟩ := mem_filter.mp hI
  have inc := mem_powerset.mp sub
  refine ⟨I,inc,?_,cap,order⟩
  by_contra! h
  have more : (F \ I).Nonempty := by
    refine sdiff_nonempty.mpr fun rev => ?_
    exact h.not_ge ((Subset.antisymm rev inc) ▸ big)
  obtain ⟨a,ha,low⟩ := exists_min_image (F \ I) w more
  obtain ⟨aF,no⟩ := mem_sdiff.mp ha
  have go : insert a I ∈ allowed := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset aF inc),?_,?_⟩
    · rw [sum_insert no]
      linarith [atom a aF]
    intro i hi j hj
    have j1 : j ∈ F \ I := mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun hj' => (mem_sdiff.mp hj).2 (mem_insert_of_mem hj')⟩
    rcases mem_insert.mp hi with rfl | inI
    · exact low j j1
    exact order i inI j j1
  have e := best (insert a I) go
  rw [card_insert_of_notMem no] at e
  omega

theorem split (t0 : 0 ≤ t) (m : 0 < M) (big : t ≤ size (pre A f F))
    (atom : ∀ i ∈ F, count A f i ≤ t) :
    ∃ I J : Finset Y, I ∪ J = F ∧ Disjoint I J ∧
      t ≤ size (pre A f I) ∧ size (pre A f I) ≤ 2*t ∧
      ∀ i ∈ I, ∀ j ∈ J, weight A f M i ≤ weight A f M j := by
  rw [←total] at big
  obtain ⟨I,hI,low,high,ord⟩ := initial t0 big atom
  rw [total] at low high
  exact ⟨I,F \ I,union_sdiff_of_subset hI,disjoint_sdiff,low,high,
    fun i hi j hj => div_le_div_of_nonneg_right (ord i hi j hj) m.le⟩

end Incidence.Labels
