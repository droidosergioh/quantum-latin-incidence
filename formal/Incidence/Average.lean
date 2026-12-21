module

public import Incidence.Penalty

/-! # Averaging the clipped loss with the single-cell marginal -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def columnCost (S : Finset E) (P : Finset (Finset E)) (n p σ θ : ℝ) (W : Space E) :=
  ∑ s ∈ S, clipped P p σ θ s * law n W s

theorem Data.trace_eq (D : Data S P p n γ σ η a θ) (W : Space E) :
    normal n W * ∑ s ∈ S, relative P W s = traceSum n P W := by
  have g : (∑ s ∈ S, relative P W s) =
      n * ∑ y ∈ covered P, normal n (region P y) * overlap W (region P y) := by
    refine (sum_subset D.cov.sub (f:=relative P W)
      (fun s _ sg => by rw [relative,ite_eq_right sg])).symm.trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun s sg => ?_
    rw [relative,ite_eq_left sg,normal]
    have rp := D.r_pos sg
    have np := D.order
    field_simp
  rw [g,traceSum]
  ring

theorem Data.mean_Q (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    averageQ S P n p σ θ (region P x) + (25/48) * averageF S P n p σ (region P x) ≤
      degree S P n p (region P x) - kappa p (region P x) + σ -
      σ*traceSum n P (region P x) + (4/15) * columnCost S P n p σ θ (region P x) := by
  let W := region P x
  have pt : ∀ s ∈ S, law n W s * penalty P p σ θ W s +
      (25/48)*(law n W s * saving σ (normalizedOverlap P p W s)) ≤
      σ*normal n W*((if touches P W s then 1 else 0)-relative P W s) +
        (4/15) * (clipped P p σ θ s * law n W s) := by
    intro s hs
    have c := mul_le_mul_of_nonneg_left (D.discount W s) (law_nonneg D.order W s)
    have g := mul_le_mul_of_nonneg_left
      (weight_discount P W s (D.tight.unit s hs) (D.relative_le W s))
      (mul_pos D.lower (normal_pos D.order (D.r_pos hx))).le
    change σ*normal n W*(weight W s*(1-relative P W s)) ≤ _ at g
    unfold law at *
    linarith
  have le := sum_le_sum pt
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
    ←size_filter S (touches P W)] at le
  have f : σ * (normal n W * size (S.filter (touches P W))) ≤
      degree S P n p W - kappa p W + σ := D.ratio hx
  have g := congrArg (fun z => σ*z) (D.trace_eq W)
  change (∑ s ∈ S, law n W s * penalty P p σ θ W s) +
    (25/48) * (∑ s ∈ S, law n W s * saving σ (normalizedOverlap P p W s)) ≤
    degree S P n p W - kappa p W + σ - σ*traceSum n P W +
      (4/15) * ∑ s ∈ S, clipped P p σ θ s * law n W s
  linarith only [g,f,le]

theorem weighted_clip {t z : ℝ} (th : 0 < θ) (lo : 0 ≤ z) (hi : z ≤ 2*θ) :
    z*t ≤ (3/2)*z + θ*(t-1)^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*θ by positivity)
  linarith [sq_nonneg (2*θ*(t-1)-z), mul_le_mul_of_nonneg_right hi lo]

omit [FiniteDimensional ℂ E] in
theorem Data.clipped_total (D : Data S P p n γ σ η a θ) :
    (∑ s ∈ S, clipped P p σ θ s) ≤
      ∑ x ∈ covered P, excess p σ (region P x) := by
  refine le_trans (sum_subset D.cov.sub (f:=clipped P p σ θ)
    (fun s _ sg => by rw [clipped,ite_eq_right sg])).symm.le ?_
  refine sum_le_sum fun x hx => ?_
  rw [clipped,ite_eq_left hx,max_eq_left (D.excess_nn hx)]
  exact min_le_right _ _

theorem Data.column_bill (D : Data S P p n γ σ η a θ) :
    (∑ x ∈ covered P, columnCost S P n p σ θ (region P x)) ≤
      (3/2)*(∑ x ∈ covered P, excess p σ (region P x)) + θ * variation S n P := by
  have pt : ∀ s ∈ S, clipped P p σ θ s * column n P s ≤
      (3/2) * clipped P p σ θ s + θ*(column n P s-1)^2 := by
    intro s _
    have g := clipped_bounds D.level P p σ s
    exact weighted_clip D.level g.1 g.2
  have g := sum_le_sum pt
  rw [sum_add_distrib,←mul_sum,←mul_sum] at g
  unfold columnCost
  rw [sum_comm]
  simp_rw [←mul_sum]
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left D.clipped_total (by norm_num)) le_rfl)

theorem weighted_supplement {t z : ℝ} (sp : 0 < σ) (lo : 0 ≤ z) (hi : z ≤ 17*σ/60) :
    z*t ≤ (25/24)*z + (17/10)*σ*(t-1)^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (34/5)*σ by positivity)
  linarith only [sq_nonneg ((17/5)*σ*(t-1)-z), mul_le_mul_of_nonneg_right hi lo]

theorem Data.supplement_total (D : Data S P p n γ σ η a θ) :
    (∑ s ∈ S, supplement S P n p σ s) ≤
      (17/15)*((∑ x ∈ covered P, degree S P n p (region P x)) - σ*size (covered P)) +
      (∑ x ∈ covered P, averageF S P n p σ (region P x)) +
      (17/120)*(∑ x ∈ covered P, excess p σ (region P x)) := by
  refine le_trans (sum_subset D.cov.sub (f:=supplement S P n p σ)
    (fun s _ sg => by rw [supplement,ite_eq_right sg])).symm.le ?_
  have h : ∀ x ∈ covered P, supplement S P n p σ x ≤
      (17/15)*(degree S P n p (region P x)-σ) +
      averageF S P n p σ (region P x) + (17/120)*excess p σ (region P x) := by
    intro x hx
    rw [supplement,ite_eq_left hx]
    exact min_le_right _ _
  have g := sum_le_sum h
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at g
  unfold size
  linarith only [g]

theorem Data.supplement_bill (D : Data S P p n γ σ η a θ) :
    (∑ x ∈ covered P, averageB S P n p σ (region P x)) ≤
      (25/24)*((17/15)*((∑ x ∈ covered P, degree S P n p (region P x)) - σ*size (covered P)) +
       (∑ x ∈ covered P, averageF S P n p σ (region P x)) +
       (17/120)*(∑ x ∈ covered P, excess p σ (region P x))) +
       (17/10)*σ*variation S n P := by
  have pt : ∀ s ∈ S, supplement S P n p σ s * column n P s ≤
      (25/24)*supplement S P n p σ s + (17/10)*σ*(column n P s-1)^2 := by
    intro s _
    have g := D.supplement_bounds s
    exact weighted_supplement D.lower g.1 g.2
  have g := sum_le_sum pt
  rw [sum_add_distrib,←mul_sum,←mul_sum] at g
  unfold averageB
  rw [sum_comm]
  simp_rw [←sum_mul]
  simp_rw [mul_comm _ (supplement S P n p σ _)]
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left D.supplement_total (by norm_num)) le_rfl)

end Incidence.Groups

