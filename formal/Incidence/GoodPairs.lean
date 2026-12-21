module

public import Incidence.Eligibility

/-! # The number of eligible perpendicular pairs
A weighted first-moment argument. Diagonal weight is charged separately. -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

variable {L : E → E → ℝ} {m : ℝ} {u : E}

theorem Data.pair_bound (D : Data S P p n γ σ η a θ)
    (f : Coupling S L m) (hu : u ∈ covered P) (hs : x ∈ S) (ht : y ∈ S)
    (low : pairQ S P n p σ θ (region P u) x y < θ) :
    joint L (region P u) x y ≤ pairMark P p σ θ (region P u) x y +
        (if x = y then m * weight (region P u) x else 0) := by
  let W := region P u
  have wx := weight_unit W (D.tight.unit x hs)
  have nx := weight_nonneg W x
  have wy := weight_unit W (D.tight.unit y ht)
  have mark := mark_nn P p σ θ W x y
  by_cases e : x = y
  · subst y
    rw [joint,f.diag x hs,ite_eq_left rfl]
    have b := mul_le_of_le_one_left (mul_nonneg f.positive.le nx) wx
    exact b.trans (le_add_of_nonneg_left mark)
  rw [joint,ite_eq_right e,add_zero]
  by_cases orth : ⟪y,x⟫_ℂ = 0
  · rw [pairMark,ite_eq_left (D.eligible_of_low hu low orth)]
    have g := mul_le_mul (f.off _ hs _ ht e) wy (weight_nonneg _ _) zero_le_one
    exact (mul_le_mul_of_nonneg_left (g.trans_eq (one_mul _)) nx).trans
      ((mul_one _).le.trans wx)
  rw [f.support _ hs _ ht e orth,zero_mul,mul_zero]
  exact mark

theorem Data.pointwise (D : Data S P p n γ σ η a θ)
    (f : Coupling S L m) (hu : u ∈ covered P) (hs : x ∈ S) (ht : y ∈ S) :
    θ * joint L (region P u) x y ≤
      pairQ S P n p σ θ (region P u) x y * joint L (region P u) x y +
      θ * (pairMark P p σ θ (region P u) x y +
        (if x = y then m * weight (region P u) x else 0)) := by
  let W := region P u
  have jp := f.joint_nn W hs ht
  by_cases low : pairQ S P n p σ θ W x y < θ
  · have g := D.pair_bound f hu hs ht low
    have q : 0 ≤ pairQ S P n p σ θ W x y := by
      unfold pairQ
      have g₁ : 0 ≤ excess p σ W := D.excess_nn hu
      linarith only [g₁,D.penalty_nn W x,D.penalty_nn W y,
        (D.supplement_bounds x).1,(D.supplement_bounds y).1]
    exact (mul_le_mul_of_nonneg_left g D.level.le).trans
      (le_add_of_nonneg_left (mul_nonneg q jp))
  have g : 0 ≤ (if x = y then m*weight W x else 0) := by
    split
    · exact mul_nonneg f.positive.le (weight_nonneg _ _)
    exact le_rfl
  exact (mul_le_mul_of_nonneg_right (le_of_not_gt low) jp).trans
    (le_add_of_nonneg_right (mul_nonneg D.level.le (add_nonneg (mark_nn _ _ _ _ _ _ _) g)))

theorem Data.marked_pairs (D : Data S P p n γ σ η a θ)
    (f : Coupling S L m) (hu : u ∈ covered P) :
    θ * scalePair n m (region P u) ≤
      scalePair n m (region P u) * cost S P n p σ θ (region P u) +
        θ * (goodCount S P p σ θ (region P u) + m * (n*r (region P u))) := by
  have g := sum_le_sum (s:=S) (fun x hx =>
    sum_le_sum (s:=S) (fun y hy => D.pointwise f hu hx hy))
  simp only [sum_add_distrib,←mul_sum,f.total D.tight D.order (D.r_pos hu),
    f.cost D.tight D.order (D.r_pos hu)] at g
  have eq : (∑ x ∈ S, ∑ y ∈ S, if x = y then m * weight (region P u) x else 0) =
      m * (n*r (region P u)) := by
    rw [←D.tight.weight_sum,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simp [hx]
  rw [eq] at g
  exact g

end Incidence.Groups
