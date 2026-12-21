module

public import Incidence.Degrees

/-! # Choosing one square and one reference row -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

def rowAt (X : Cell n → E) (i : Fin n) := univ.image fun j => X (i,j)

theorem Square.reference (q : Square X) (i : Fin n) : Reference (rowAt X i) := by
  obtain ⟨e,he⟩ := q.rows i
  simp only [rowAt,he]
  exact Support.reference e

theorem Square.support_sum (q : Square X) :
    (∑ i, ∑ x ∈ points X, Incidence.size (supp id (rowAt X i) x)) = totalDegree (points X) := by
  rw [sum_comm,totalDegree]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [points,sum_image q.injective.injOn,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hi : Function.Injective (fun j => X (i,j)) := by
    intro j l e
    exact congrArg Prod.snd (q.injective e)
  rw [supp,size_filter,rowAt,sum_image hi.injOn]
  rfl

theorem Square.pick_row (q : Square X) (hn : 0 < (n:ℝ))
    (cap : totalDegree (points X) ≤ 2*(n:ℝ)^3*p) :
    ∃ B : Finset E, Reference B ∧
      ∑ x ∈ points X, Incidence.size (supp id B x) ≤ 2*(n:ℝ)^2*p := by
  have g : (∑ i, ∑ x ∈ points X, Incidence.size (supp id (rowAt X i) x)) ≤
      ∑ _i : Fin n, 2*(n:ℝ)^2*p := by
    rw [q.support_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact cap.trans_eq (by ring)
  have live : (univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,Nat.cast_pos.mp hn⟩,mem_univ _⟩
  obtain ⟨i,_,h⟩ := exists_le_of_sum_le live g
  exact ⟨rowAt X i,q.reference _,h⟩

theorem Family.n_pos (q : Family f) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (by have := q.order; omega)

theorem Family.k_pos (q : Family f) : 0 < (k:ℝ) := Nat.cast_pos.mpr q.many

theorem Family.param_eq (q : Family f) :
    (k:ℝ)*parameter n k = (n:ℝ)-1 := mul_div_cancel₀ _ q.k_pos.ne'

variable [FiniteDimensional ℂ E]

theorem Family.count (q : Family f) : (k:ℝ) ≤ (n:ℝ)-1 := by
  have g : k+1 ≤ n := by have := q.size_bound; have := q.order; omega
  rw [le_sub_iff_add_le]
  exact_mod_cast g

theorem Family.param (q : Family f) : 1 ≤ parameter n k :=
  (one_le_div q.k_pos).mpr q.count

theorem Family.rate (q : Family f) : (n:ℝ) ≤ ((k:ℝ)+1)*parameter n k := by
  linarith [q.param_eq,q.param]

theorem Family.budget (q : Family f) :
    (∑ i, (rankOf proj (points (f i)):ℝ)) ≤ k*n*parameter n k := by
  have g : (∑ i, (d (space (f i)):ℝ)) ≤ ((n-1:ℕ):ℝ)^2 + k := by
    exact_mod_cast q.rank_total
  rw [Nat.cast_sub (show 1 ≤ n by have := q.order; omega),Nat.cast_one] at g
  simp_rw [projector_dimension]
  linarith [q.count,congrArg (fun x => (n:ℝ)*x) q.param_eq]

theorem Family.total (q : Family f) :
    ∑ i, totalDegree (points (f i)) ≤ k*(n:ℝ)^3*parameter n k := by
  refine q.degree_bound.trans ?_
  have h := mul_le_mul_of_nonneg_left q.count (sq_nonneg (n:ℝ))
  linarith [congrArg (fun x => (n:ℝ)^3*x) q.param_eq]

theorem Family.pick (q : Family f) (ha : 0 < a) (ca : a ≤ 1) :
    ∃ i, totalDegree (points (f i)) ≤ (1+a)*(n:ℝ)^3*parameter n k ∧
      a*(rankOf proj (points (f i)):ℝ) ≤ 2*n*parameter n k := by
  have g : (∑ i, (totalDegree (points (f i)) +
      a*n^2*(rankOf proj (points (f i)):ℝ))) ≤
      ∑ _i : Fin k, (1+a)*(n:ℝ)^3*parameter n k := by
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    linarith [q.total,mul_le_mul_of_nonneg_left q.budget
      (show 0 ≤ a*n^2 by positivity)]
  have live : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,q.many⟩,mem_univ _⟩
  obtain ⟨i,_,h⟩ := exists_le_of_sum_le live g
  have d0 : 0 ≤ totalDegree (points (f i)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg _ _
  refine ⟨i,(le_add_of_nonneg_right (by positivity)).trans h,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos q.n_pos)
  have z : 0 ≤ (n:ℝ)^3*parameter n k :=
    mul_nonneg (by positivity) (zero_le_one.trans q.param)
  linarith [mul_le_mul_of_nonneg_right ca z]

end Incidence.Arrays
