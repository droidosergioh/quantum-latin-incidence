module

public import Incidence.Average

/-! # The cell-weighted variance and total cost -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

theorem Data.cost_total (D : Data S P p n γ σ η a θ) :
    (∑ x ∈ covered P, cost S P n p σ θ (region P x)) ≤
      (229/72)*((∑ x ∈ covered P, degree S P n p (region P x)) - σ*size (covered P)) +
      2*σ*(n^2-size (covered P)) := by
  have pt : ∀ x ∈ covered P, cost S P n p σ θ (region P x) ≤
      2*degree S P n p (region P x) - excess p σ (region P x)
        - 2*σ*traceSum n P (region P x) +
        (8/15)*columnCost S P n p σ θ (region P x) -
        (25/24)*averageF S P n p σ (region P x) + averageB S P n p σ (region P x) := by
    intro x hx
    unfold cost excess
    linarith only [D.mean_Q hx]
  have g := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at g
  have h := mul_le_mul_of_nonneg_left D.trace_lower D.lower.le
  have xn : 0 ≤ ∑ x ∈ covered P, excess p σ (region P x) :=
    sum_nonneg fun _ hx => D.excess_nn hx
  have vn : 0 ≤ variation S n P := sum_nonneg fun _ _ => sq_nonneg _
  have bill := D.supplement_bill
  -- Apply the threshold identity only to the factor in front of the variance.
  have cc := D.column_bill
  have coef := congrArg (fun z => z * variation S n P) D.threshold_eq
  linarith only [g,h,cc,coef,bill,xn,mul_nonneg D.lower.le vn]

omit [FiniteDimensional ℂ E] in
theorem Data.degree_total (D : Data S P p n γ σ η a θ) (ha : 0 < a) (ca : a ≤ 1)
    (cap : totalDegree S ≤ (1+a)*n^3*p) :
    (1-a)^2 * (∑ x ∈ covered P, degree S P n p (region P x)) ≤ (1+a)*n^2 := by
  simp only [degree,←sum_div,←mul_div_assoc]
  rw [div_le_iff₀ (mul_pos D.order D.base)]
  exact (D.cov.neighbor_count ha.le ca).trans (cap.trans_eq (by ring))

/-- The gap is specified before the tolerance of the incidence estimate.
This is the only scalar comparison needed to choose the pivot group. -/
def Room (σ a b c : ℝ) :=
  (229/72+b)*(1+a) < (1-a)^2*((c+(373/72)*σ)*(1-a)-2*σ)

theorem Data.pivot (D : Data S P p n γ σ η a θ) (ha : 0 < a) (ca : a < 1)
    (cap : totalDegree S ≤ (1+a)*n^3*p) (large : (1-a)*n^2 ≤ size (covered P))
    (bp : 0 < b) (cp : 0 < c) (room : Room σ a b c) :
    ∃ x ∈ covered P, cost S P n p σ θ (region P x) + b*degree S P n p (region P x) < c := by
  apply exists_lt_of_sum_lt
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  let L := ∑ x ∈ covered P, degree S P n p (region P x)
  have f : (1-a)^2 * L ≤ (1+a)*n^2 := D.degree_total ha ca.le cap
  have t : (229/72+b)*L < (c+(373/72)*σ)*size (covered P) - 2*σ*n^2 := by
    have low := mul_le_mul_of_nonneg_left f (show 0 ≤ 229/72+b by positivity)
    have h := mul_lt_mul_of_pos_right (show _ < _ from room) (sq_pos_of_pos D.order)
    have g := mul_le_mul_of_nonneg_left large
      (show 0 ≤ (1-a)^2 * (c+(373/72)*σ) from mul_nonneg (sq_nonneg _)
        (add_nonneg cp.le (mul_nonneg (by norm_num) D.lower.le)))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-a))
    linarith only [low,h,g]
  change (∑ x ∈ covered P, cost S P n p σ θ (region P x)) + b*L < size (covered P)*c
  unfold L at *
  linarith only [t,D.cost_total]

end Incidence.Groups

