module

public import Incidence.Choice

/-! # The row, column and other-square contribution to a pair of cells -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

def other (f : Fin k → Cell n → E) (i : Fin k) (s t : Cell n) :=
  (if s.1 = t.1 then (1:ℝ) else 0) + (if s.2 = t.2 then 1 else 0) +
    ∑ j ∈ univ.erase i, wt (f j s) (f j t)

theorem other_nn (f : Fin k → Cell n → E) (i : Fin k) (s t : Cell n) :
    0 ≤ other f i s t := by
  refine add_nonneg (add_nonneg ?_ ?_) (sum_nonneg fun _ _ => wt_nonneg _ _)
  all_goals split <;> norm_num

theorem other_symm (f : Fin k → Cell n → E) (i : Fin k) (s t : Cell n) :
    other f i s t = other f i t s := by
  simp only [other,eq_comm (a:=s.1) (b:=t.1),eq_comm (a:=s.2) (b:=t.2)]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => wt_symm _ _)

theorem Family.diagonal (q : Family f) (i : Fin k) (s : Cell n) :
    other f i s s = (k:ℝ)+1 := by
  have g : ∀ j, wt (f j s) (f j s) = 1 := by
    intro j
    rw [wt,inner_self_eq_norm_sq_to_K,(q.square j).unit]
    simp
  simp only [other,ite_true,g,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,Nat.cast_sub q.many,Nat.cast_one]
  ring

theorem Family.off (q : Family f) (i : Fin k) (ne : s ≠ t) :
    other f i s t ≤ 1 := by
  by_cases e : s.1 = t.1
  · have h : s.2 ≠ t.2 := fun g => ne (Prod.ext e g)
    have z : ∀ j, wt (f j s) (f j t) = 0 :=
      fun j => wt_eq_zero.mpr ((q.square j).row_orthogonal ne e)
    simp [other,e,h,z]
  by_cases h : s.2 = t.2
  · have z : ∀ j, wt (f j s) (f j t) = 0 :=
      fun j => wt_eq_zero.mpr ((q.square j).col_orthogonal ne h)
    simp [other,e,h,z]
  rw [other,ite_eq_right e,ite_eq_right h,zero_add,zero_add]
  exact q.one ne _ _ (fun j => wt_eq_zero.mpr)
    (fun j => wt_one ((q.square j).unit _) ((q.square j).unit _))

theorem Family.support (q : Family f) (i : Fin k) (ne : s ≠ t)
    (hit : ⟪f i t,f i s⟫_ℂ ≠ 0) : other f i s t = 0 := by
  have yes : ⟪f i s,f i t⟫_ℂ ≠ 0 := by
    intro h
    exact hit (by rw [←inner_conj_symm,h,map_zero])
  have e : s.1 ≠ t.1 := fun g => yes ((q.square i).row_orthogonal ne g)
  have h : s.2 ≠ t.2 := fun g => yes ((q.square i).col_orthogonal ne g)
  rw [other,ite_eq_right e,ite_eq_right h,zero_add,zero_add]
  exact sum_eq_zero fun j hj => wt_eq_zero.mpr
    (((q.pairs j i (mem_erase.mp hj).1).product ne).resolve_right yes)

theorem Family.contract (q : Family f) (i : Fin k) (s : Cell n) (x : E) :
    ∑ t, other f i s t * wt (f i t) x = ((k:ℝ)+1)*‖x‖^2 := by
  have row : (∑ t, (if s.1 = t.1 then (1:ℝ) else 0) * wt (f i t) x) = ‖x‖^2 := by
    rw [Fintype.sum_prod_type]
    simpa using (q.square i).row_mass s.1 x
  have col : (∑ t, (if s.2 = t.2 then (1:ℝ) else 0) * wt (f i t) x) = ‖x‖^2 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa using (q.square i).col_mass s.2 x
  have g : (∑ t, (∑ j ∈ univ.erase i, wt (f j s) (f j t)) * wt (f i t) x) =
      ((k:ℝ)-1)*‖x‖^2 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ univ.erase i, ‖x‖^2 := by
        refine sum_congr rfl fun j hj => ?_
        have h := (q.pairs j i (mem_erase.mp hj).1).mass (f j s) x
        rw [(q.square j).unit,one_pow,one_mul] at h
        simp_rw [wt_symm (f j s)]
        exact h
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
          Fintype.card_fin,Nat.cast_sub q.many,Nat.cast_one]
  simp only [other,add_mul,sum_add_distrib,row,col,g]
  ring

end Incidence.Arrays
