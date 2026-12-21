module

public import Incidence.Transport
public import Incidence.Midpoint

/-! # Outside mass and the cost of a large joint dimension -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def outside (S : Finset E) (P : Finset (Finset E)) (n : ℝ) (R W : Space E) :=
  ∑ s ∈ S, if touches P W s then 0 else law n R s

theorem Data.dimension_charge (D : Data S P p n γ σ η a θ)
    (W R : Space E) (rp : 0 < r R) :
    r W + r (R ⊓ Wᗮ) ≤
      (degree S P n p W + kappa p R * outside S P n R W)*p := by
  have np := D.order
  have pp := D.base
  have pt : ∀ s ∈ S, weight W s + weight (R ⊓ Wᗮ) s ≤
      (if touches P W s then 1 else 0) +
      (n*r R) * (if touches P W s then 0 else law n R s) := by
    intro s hs
    by_cases hit : touches P W s
    · simp only [ite_eq_left hit, mul_zero, add_zero]
      have id : weight W s + weight Wᗮ s = 1 := by
        rw [weight,weight,← norm_sq_eq_add_norm_sq_starProjection,D.tight.unit s hs,one_pow]
      exact (add_le_add le_rfl (weight_mono inf_le_right _)).trans id.le
    have zero : weight W s = 0 :=
      weight_zero.mpr (Classical.byContradiction fun g => hit (Or.inl g))
    rw [ite_eq_right hit, ite_eq_right hit,zero,law,normal,← mul_assoc,
        mul_one_div_cancel (mul_pos np rp).ne',one_mul]
    exact add_le_add le_rfl (weight_mono inf_le_left _)
  have f := sum_le_sum pt
  rw [sum_add_distrib,D.tight.weight_sum,D.tight.weight_sum,
      sum_add_distrib,←size_filter S (touches P W),←mul_sum] at f
  apply le_of_mul_le_mul_left _ np
  unfold degree kappa neighbors outside
  field_simp
  linarith only [f]

theorem normalized_upper (P : Finset (Finset E)) (W R : Space E) (s : E)
    (miss : ¬ touches P W s) (pp : 0 < p) :
    normalizedOverlap P p R s ≤ (r R - overlap R W)/p := by
  rw [overlap_symm R W]
  unfold normalizedOverlap
  split
  next h =>
    have sub : region P s ≤ Wᗮ :=
      Classical.byContradiction fun g => miss (Or.inr ⟨h,g⟩)
    rw [overlap_symm R]
    exact div_le_div_of_nonneg_right
      (by linarith only [overlap_mono sub R,overlap_compl W R]) pp.le
  exact div_nonneg (sub_nonneg.mpr (overlap_upper W R)) pp.le

theorem Data.large_saving (D : Data S P p n γ σ η a θ) (W R : Space E)
    (above : σ/8 < h)
    (bound : r R - overlap R W ≤ (2*h-σ/8)*p) :
    8*(θ-h)*outside S P n R W ≤ averageF S P n p σ R := by
  unfold outside averageF
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  split
  · rw [mul_zero]
    exact mul_nonneg (law_nonneg D.order _ _) (saving_bounds D.lower _).1
  next miss =>
    have f := (normalized_upper P W R s miss D.base).trans
      ((div_le_iff₀ D.base).mpr bound)
    rw [mul_comm (8*(θ-h))]
    apply mul_le_mul_of_nonneg_left _ (law_nonneg D.order _ _)
    apply le_min (by linarith only [above,D.scale])
    apply le_trans _ (le_max_right _ _)
    linarith only [D.scale,f]


/-- Convert an outside charge to one half of the two-cell estimate. -/
theorem Data.crossed_charge (D : Data S P p n γ σ η a θ)
    (hx : x ∈ covered P) (hy : y ∈ covered P)
    (above : σ/8 < h) (below : h < θ)
    (large : (σ+σ/8)*p < r (region P x) + r (region P y ⊓ (region P x)ᗮ))
    (bound : r (region P y) - overlap (region P y) (region P x) ≤ (2*h-σ/8)*p) :
    θ-h ≤ (17/15)*(degree S P n p (region P x)-σ) +
      averageF S P n p σ (region P y) + (17/120)*excess p σ (region P y) := by
  let z := outside S P n (region P y) (region P x)
  let g := degree S P n p (region P x)-σ
  let e := excess p σ (region P y)
  have eg : 0 ≤ g := sub_nonneg.mpr (D.degree_lower hx)
  have ee : 0 ≤ e := D.excess_nn hy
  have sp := D.lower
  have charge : σ/8 ≤ g+σ*z+e/8 := by
    by_cases small : z ≤ 1/8
    · have h₁ := lt_of_lt_of_le large
        (D.dimension_charge _ _ (D.r_pos hy))
      have h₂ : σ+σ/8 < (g+σ) + (e+σ)*z := by
        dsimp only [g,e,z,excess]
        simp only [sub_add_cancel]
        exact lt_of_mul_lt_mul_right h₁ D.base.le
      linarith only [h₂,mul_le_mul_of_nonneg_left small ee]
    have big := mul_le_mul_of_nonneg_left (le_of_not_ge small) sp.le
    linarith only [big,eg,ee]
  have saved : 8*(θ-h)*z ≤ averageF S P n p σ (region P y) :=
    D.large_saving _ _ above bound
  have l : 8*(θ-h) ≤ 17*σ/15 := by linarith only [above,D.scale]
  have h₁ := mul_le_mul_of_nonneg_left charge
    (show 0 ≤ 8*(θ-h) by linarith only [below])
  change θ-h ≤ (17/15)*g + averageF S P n p σ (region P y) + (17/120)*e
  apply le_of_mul_le_mul_left _ sp
  linarith only [h₁,mul_le_mul_of_nonneg_left saved sp.le,
    mul_le_mul_of_nonneg_right l eg,mul_le_mul_of_nonneg_right l ee]

theorem Data.overlap_gap (D : Data S P p n γ σ η a θ) (W R U : Space E)
    (minW : σ*p ≤ r W)
    (large : (σ+σ/8)*p < r W + r (R ⊓ Wᗮ))
    (price : h*p = r U - p*σ + (r W-overlap U W) + (r R-overlap U R)) :
    r R - overlap R W ≤ (2*h-σ/8)*p := by
  rw [overlap_symm R W]
  linarith only [large,minW,price,D.tight.joint D.order U W R]

end Incidence.Groups
