module

public import Incidence.GoodPairs

/-! # Summing the geometric incidence bound on whole group pairs -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def visible (W : Space E) (X : Finset E) := if ¬ sp X ≤ Wᗮ then size X else 0

def LowIncidence (P : Finset (Finset E)) (p σ θ c : ℝ) :=
  ∀ W : Space E, ∀ A ∈ P, ∀ B ∈ P, fits p σ θ W (sp A) (sp B) →
    perpendicular A B ≤ c/p * size A * size B

theorem visible_nn (W : Space E) (X : Finset E) : 0 ≤ visible W X := by
  unfold visible size
  split <;> positivity

theorem Cover.visible_bound (cov : Cover S P p γ σ η a) (W : Space E) :
    ∑ X ∈ P, visible W X ≤ size (neighbors S P W) := by
  have g : (∑ X ∈ P, visible W X) = size ((covered P).filter (touches P W)) := by
    rw [size_filter,cov.total]
    refine sum_congr rfl fun X hx => ?_
    have e : (∑ x ∈ X, if touches P W x then (1:ℝ) else 0) =
        ∑ _x ∈ X, if ¬ sp X ≤ Wᗮ then (1:ℝ) else 0 :=
      sum_congr rfl fun x h => by simp only [cov.touches_iff W hx h]
    rw [e,sum_const,nsmul_eq_mul,visible]
    split <;> simp [size]
  exact g.le.trans (size_mono (filter_subset_filter _ cov.sub))

theorem Cover.split_pairs (cov : Cover S P p γ σ η a) (W : Space E) :
    goodCount S P p σ θ W =
      ∑ B ∈ P, ∑ A ∈ P, ∑ x ∈ B, ∑ y ∈ A, pairMark P p σ θ W x y := by
  let f := pairMark P p σ θ W
  have g : (∑ x ∈ S, ∑ y ∈ S, f x y) =
      ∑ x ∈ covered P, ∑ y ∈ covered P, f x y := by
    have e : ∀ x, (∑ y ∈ covered P, f x y) = ∑ y ∈ S, f x y :=
      fun x => sum_subset cov.sub fun y _ hy =>
        by unfold f; rw [pairMark,ite_eq_right (fun l => hy l.2.1)]
    simp_rw [e]
    symm
    exact sum_subset cov.sub fun x _ hx => sum_eq_zero fun y _ =>
      by unfold f; rw [pairMark,ite_eq_right (fun l => hx l.1)]
  refine g.trans ?_
  rw [cov.total]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm (s:=P) (t:=B)]
  exact sum_congr rfl fun x _ => cov.total (f x)

theorem Cover.count_pair (cov : Cover S P p γ σ η a) (W : Space E)
    (ap : A ∈ P) (bp : B ∈ P) :
    (∑ x ∈ B, ∑ y ∈ A, pairMark P p σ θ W x y) =
      if fits p σ θ W (sp A) (sp B) then perpendicular A B else 0 := by
  by_cases ok : fits p σ θ W (sp A) (sp B)
  · rw [ite_eq_left ok,perpendicular]
    refine sum_congr rfl fun x hx => ?_
    rw [size_filter]
    refine sum_congr rfl fun y hy => ?_
    simp only [pairMark,eligible,in_union bp hx,in_union ap hy,cov.region_eq bp hx,
      cov.region_eq ap hy,ok,true_and]
  rw [ite_eq_right ok]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  simp only [pairMark,eligible,cov.region_eq bp hx,cov.region_eq ap hy,ok,false_and,and_false,
    ite_false]

theorem Cover.estimate (cov : Cover S P p γ σ η a) (W : Space E)
    (inc : LowIncidence P p σ θ c) (pp : 0 < p) (cp : 0 < c) :
    goodCount S P p σ θ W ≤ c/p * size (neighbors S P W)^2 := by
  rw [cov.split_pairs]
  have low := div_pos cp pp
  calc
    _ ≤ ∑ B ∈ P, ∑ A ∈ P, c/p * visible W A * visible W B := by
      refine sum_le_sum fun B bp => sum_le_sum fun A ap => ?_
      rw [cov.count_pair W ap bp]
      split
      next ok =>
        rw [visible,visible,ite_eq_left ok.1,ite_eq_left ok.2.1]
        exact inc W A ap B bp ok
      exact mul_nonneg (mul_nonneg low.le (visible_nn _ _)) (visible_nn _ _)
    _ = c/p * (∑ A ∈ P, visible W A)^2 := by
      simp_rw [←sum_mul,←mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ => visible_nn _ _) (cov.visible_bound W) 2) low.le

end Incidence.Groups
