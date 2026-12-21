module

public import Incidence.SecondMoment

/-! # Counting cells after taking whole groups of neighbours -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def edge (x y : E) : ℝ := if ⟪x,y⟫_ℂ ≠ 0 then 1 else 0
def present (W : Space E) (x : E) : ℝ := if x ∉ Wᗮ then 1 else 0

def touches (P : Finset (Finset E)) (W : Space E) (x : E) : Prop :=
  x ∉ Wᗮ ∨ (x ∈ covered P ∧ ¬ region P x ≤ Wᗮ)

def neighbors (S : Finset E) (P : Finset (Finset E)) (W : Space E) :=
  S.filter (touches P W)

def totalDegree (S : Finset E) := ∑ x ∈ S, ∑ y ∈ S, edge x y

theorem edge_nonneg (x y : E) : 0 ≤ edge x y := by unfold edge; split <;> norm_num

theorem Qualified.many_outside (q : Qualified p γ σ η a X) (miss : ¬ sp X ≤ Wᗮ) :
    (1-a)*size X ≤ ∑ x ∈ X, Groups.present W x := by
  have g : (∑ x ∈ X, Groups.present W x) = size (X.filter fun x => x ∉ Wᗮ) :=
    (size_filter _ _).symm
  have h : size (inside X Wᗮ) + size (X.filter fun x => x ∉ Wᗮ) = size X := by
    unfold inside size
    exact_mod_cast card_filter_add_card_filter_not (s:=X) (fun x => x ∈ Wᗮ)
  rw [g]
  linarith [q.escape _ miss]

theorem Qualified.degree (q : Qualified p γ σ η a X) (y : E) :
    (1-a)*present (sp X) y*size X ≤ ∑ x ∈ X, edge x y := by
  by_cases h : y ∈ (sp X)ᗮ
  · rw [present,ite_eq_right (not_not.mpr h),mul_zero,zero_mul]
    exact sum_nonneg fun _ _ => edge_nonneg _ _
  have g : ¬ sp X ≤ (ℂ ∙ y)ᗮ := by
    intro e
    exact h ((mem_orthogonal _ _).mpr fun x hx =>
      mem_orthogonal_singleton_iff_inner_left.mp (e hx))
  rw [present,ite_eq_left h,mul_one]
  simpa only [Groups.present,mem_orthogonal_singleton_iff_inner_left,edge] using q.many_outside g

theorem Cover.touches_iff (cov : Cover S P p γ σ η a) (W : Space E)
    (hx : X ∈ P) (h : x ∈ X) :
    touches P W x ↔ ¬ sp X ≤ Wᗮ := by
  rw [touches,cov.region_eq hx h]
  exact ⟨fun e => e.elim (fun f l => f (l (mem_sp h))) And.right,
    fun f => Or.inr ⟨in_union hx h,f⟩⟩

theorem Cover.over_groups (cov : Cover S P p γ σ η a) (W : Space E) :
    (1-a) * (∑ x ∈ covered P, if touches P W x then (1:ℝ) else 0) ≤
      ∑ x ∈ covered P, present W x := by
  rw [cov.total,cov.total (present W),mul_sum]
  refine sum_le_sum fun X hx => ?_
  by_cases g : sp X ≤ Wᗮ
  · have f : ∀ x ∈ X, ¬ touches P W x :=
      fun x h e => (cov.touches_iff W hx h).mp e g
    simp only [sum_ite_of_false f,sum_const_zero,mul_zero]
    exact sum_nonneg fun _ _ => by unfold present; split <;> norm_num
  have f : ∀ x ∈ X, touches P W x := fun x h => (cov.touches_iff W hx h).mpr g
  rw [sum_ite_of_true f,sum_const,nsmul_eq_mul,mul_one]
  exact (cov.valid _ hx).many_outside g

theorem Cover.extent (cov : Cover S P p γ σ η a) (ha : 0 ≤ a) (W : Space E) :
    (1-a)*size (neighbors S P W) ≤ ∑ x ∈ S, present W x := by
  have g : (1-a)*(∑ x ∈ S \ covered P, if touches P W x then (1:ℝ) else 0) ≤
      ∑ x ∈ S \ covered P, present W x := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have h := (mem_sdiff.mp hx).2
    by_cases m : x ∈ Wᗮ
    · simp [present,touches,h,m]
    simp [present,touches,h,m,ha]
  simp only [sum_sdiff_eq_sub cov.sub] at g
  rw [neighbors,size_filter]
  linarith [cov.over_groups W]

theorem Cover.degree (cov : Cover S P p γ σ η a) :
    (1-a)*(∑ x ∈ covered P, ∑ y ∈ S, present (region P x) y) ≤ totalDegree S := by
  have g : (1-a)*(∑ x ∈ covered P, ∑ y ∈ S, present (region P x) y) ≤
      ∑ x ∈ covered P, ∑ y ∈ S, edge x y := by
    rw [sum_comm (s:=covered P) (t:=S),sum_comm (s:=covered P) (t:=S),mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [cov.total,cov.total (fun x => edge x y),mul_sum]
    refine sum_le_sum fun X hx => ?_
    have e : (∑ x ∈ X, present (region P x) y) = size X * present (sp X) y := by
      calc
        _ = ∑ _x ∈ X, present (sp X) y := sum_congr rfl fun x h => by rw [cov.region_eq hx h]
        _ = _ := by simp [size]
    rw [e,mul_comm (size X),←mul_assoc]
    exact (cov.valid _ hx).degree y
  exact g.trans (sum_le_sum_of_subset_of_nonneg cov.sub
      (fun _ _ _ => sum_nonneg fun _ _ => edge_nonneg _ _))

theorem Cover.neighbor_count (cov : Cover S P p γ σ η a) (ha : 0 ≤ a) (ca : a ≤ 1) :
    (1-a)^2 * (∑ x ∈ covered P, size (neighbors S P (region P x))) ≤ totalDegree S := by
  rw [sq,mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ca)).trans cov.degree
  rw [mul_sum]
  exact sum_le_sum fun _ _ => cov.extent ha _

end Incidence.Groups
