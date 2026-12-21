module

public import Incidence.Distribution

/-! # Pointwise bounds for the clipped losses -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def excess (p σ : ℝ) (W : Space E) := kappa p W - σ

def clipped (P : Finset (Finset E)) (p σ θ : ℝ) (s : E) :=
  if s ∈ covered P then min (2*θ) (max (excess p σ (region P s)) 0) else 0

def penalty (P : Finset (Finset E)) (p σ θ : ℝ) (W : Space E) (s : E) :=
  if kappa p W ≤ σ+θ then
    if s ∈ covered P then min θ (kappa p (region P s) - overlap W (region P s)/p) else θ
  else 0

def relative (P : Finset (Finset E)) (W : Space E) (s : E) :=
  if s ∈ covered P then overlap W (region P s)/r (region P s) else 0

def averageQ (S : Finset E) (P : Finset (Finset E)) (n p σ θ : ℝ) (W : Space E) :=
  ∑ s ∈ S, law n W s * penalty P p σ θ W s

def normalizedOverlap (P : Finset (Finset E)) (p : ℝ) (W : Space E) (s : E) :=
  if s ∈ covered P then overlap W (region P s) / p else 0

def averageF (S : Finset E) (P : Finset (Finset E)) (n p σ : ℝ) (W : Space E) :=
  ∑ s ∈ S, law n W s * saving σ (normalizedOverlap P p W s)

/-- Cost charged to a sampled cell. The function vanishes on the uncovered set. -/
def supplement (S : Finset E) (P : Finset (Finset E)) (n p σ : ℝ) (s : E) :=
  if s ∈ covered P then min (17*σ/60)
    ((17/15)*(degree S P n p (region P s)-σ) +
      averageF S P n p σ (region P s) + (17/120)*excess p σ (region P s))
  else 0

def averageB (S : Finset E) (P : Finset (Finset E)) (n p σ : ℝ) (W : Space E) :=
  ∑ s ∈ S, law n W s * supplement S P n p σ s

def cost (S : Finset E) (P : Finset (Finset E)) (n p σ θ : ℝ) (W : Space E) :=
  excess p σ W + 2 * averageQ S P n p σ θ W + averageB S P n p σ W

omit [FiniteDimensional ℂ E] in
theorem clipped_bounds (ht : 0 < θ) (P : Finset (Finset E)) (p σ : ℝ) (s : E) :
    0 ≤ clipped P p σ θ s ∧ clipped P p σ θ s ≤ 2*θ := by
  unfold clipped
  split
  · exact ⟨le_min (by positivity) (le_max_right _ _),min_le_left _ _⟩
  exact ⟨le_rfl,by positivity⟩

omit [FiniteDimensional ℂ E] in
theorem Data.excess_nn (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    0 ≤ excess p σ (region P x) := sub_nonneg.mpr (D.k_lower hx)

theorem Data.penalty_nn (D : Data S P p n γ σ η a θ) (W : Space E) (s : E) :
    0 ≤ penalty P p σ θ W s := by
  unfold penalty
  split
  · split
    · exact le_min D.level.le (sub_nonneg.mpr
        (div_le_div_of_nonneg_right (overlap_upper _ _) D.base.le))
    exact D.level.le
  exact le_rfl

omit [FiniteDimensional ℂ E] in
theorem Data.threshold_eq (D : Data S P p n γ σ η a θ) :
    θ = 4*σ/15 := by linarith [D.scale]

theorem Data.averageF_nn (D : Data S P p n γ σ η a θ) (W : Space E) :
    0 ≤ averageF S P n p σ W :=
  sum_nonneg fun _ _ => mul_nonneg (law_nonneg D.order _ _) (saving_bounds D.lower _).1

theorem Data.degree_lower (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    σ ≤ degree S P n p (region P x) := by
  refine (le_div_iff₀ (mul_pos D.order D.base)).mpr ?_
  have g := mul_le_mul_of_nonneg_left (D.r_lower hx) D.order.le
  exact le_trans (by linarith only [g]) (D.tight.neighbor_mass P (region P x))

theorem Data.supplement_bounds (D : Data S P p n γ σ η a θ) (s : E) :
    0 ≤ supplement S P n p σ s ∧ supplement S P n p σ s ≤ 17*σ/60 := by
  have sp := D.lower
  unfold supplement
  split
  next h =>
    have h₁ := sub_nonneg.mpr (D.degree_lower h)
    have h₂ := D.averageF_nn (region P s)
    have h₃ := D.excess_nn h
    exact ⟨le_min (by positivity) (by positivity),min_le_left _ _⟩
  exact ⟨le_rfl,by positivity⟩

theorem Data.averageB_nn (D : Data S P p n γ σ η a θ) (W : Space E) :
    0 ≤ averageB S P n p σ W :=
  sum_nonneg fun _ _ => mul_nonneg (law_nonneg D.order _ _) (D.supplement_bounds _).1

theorem Data.cost_lower (D : Data S P p n γ σ η a θ) (W : Space E) :
    excess p σ W ≤ cost S P n p σ θ W := by
  have g : 0 ≤ averageQ S P n p σ θ W :=
    sum_nonneg fun _ _ => mul_nonneg (law_nonneg D.order _ _) (D.penalty_nn W _)
  unfold cost
  linarith only [g,D.averageB_nn W]

theorem Data.relative_le (D : Data S P p n γ σ η a θ) (W : Space E) (s : E) :
    relative P W s ≤ 1 := by
  unfold relative
  split
  next h => exact (div_le_one (D.r_pos h)).mpr (overlap_upper _ _)
  exact zero_le_one

theorem Data.clip_bound (D : Data S P p n γ σ η a θ) (W : Space E) (s : E) :
    penalty P p σ θ W s ≤ σ*(1-relative P W s) + (θ/σ)*clipped P p σ θ s := by
  have dp := D.lower
  have tp := D.level
  unfold penalty
  split
  next low =>
    by_cases sg : s ∈ covered P
    · have cmp : overlap W (region P s)/p ≤ kappa p (region P s) :=
        div_le_div_of_nonneg_right (overlap_upper _ _) D.base.le
      have high : overlap W (region P s)/p ≤ σ+θ := by
        rw [overlap_symm]
        exact (div_le_div_of_nonneg_right (overlap_upper _ _) D.base.le).trans low
      have e : overlap W (region P s)/p/kappa p (region P s) =
          overlap W (region P s)/r (region P s) := by
        have pp := D.base
        unfold kappa
        rw [div_div_div_cancel_right₀ pp.ne']
      have g := clip dp tp (dp.trans_le (D.k_lower sg)) cmp high
      rw [e] at g
      rw [ite_eq_left sg,relative,ite_eq_left sg,clipped,ite_eq_left sg]
      exact g
    simp only [ite_eq_right sg,relative,clipped,sub_zero,mul_one,mul_zero,add_zero]
    linarith [D.scale]
  exact add_nonneg (mul_nonneg dp.le (sub_nonneg.mpr (D.relative_le W s)))
    (mul_nonneg (div_nonneg tp.le dp.le) (clipped_bounds tp _ _ _ _).1)

theorem Data.normalized_lower (D : Data S P p n γ σ η a θ) (W : Space E) (s : E) :
    σ * relative P W s ≤ normalizedOverlap P p W s := by
  unfold relative normalizedOverlap
  split
  next hs =>
    have f := mul_le_mul_of_nonneg_right (D.r_lower hs) (overlap_nonneg W (region P s))
    have pp := D.base
    have rp := D.r_pos hs
    field_simp
    linarith only [f]
  simp

theorem Data.discount (D : Data S P p n γ σ η a θ) (W : Space E) (s : E) :
    penalty P p σ θ W s + (25/48) * saving σ (normalizedOverlap P p W s) ≤
      σ*(1-relative P W s) + (4/15)*clipped P p σ θ s := by
  have sp := D.lower
  by_cases f : 0 < saving σ (normalizedOverlap P p W s)
  · have c : penalty P p σ θ W s ≤ θ := by
      unfold penalty
      split
      · split
        · exact min_le_left _ _
        exact le_rfl
      exact D.level.le
    linarith only [saving_cost sp f,D.normalized_lower W s,c,D.scale,
      (clipped_bounds D.level P p σ s).1]
  have g := D.clip_bound W s
  rw [show θ / σ = 4/15 from (div_eq_iff sp.ne').mpr (by linarith [D.scale])] at g
  linarith only [g,le_of_not_gt f]

theorem weight_discount (P : Finset (Finset E)) (W : Space E) (s : E) (hu : ‖s‖ = 1)
    (le : relative P W s ≤ 1) :
    weight W s * (1-relative P W s) ≤ (if touches P W s then 1 else 0) - relative P W s := by
  by_cases t : touches P W s
  · rw [ite_eq_left t]
    exact mul_le_of_le_one_left (sub_nonneg.mpr le) (weight_unit _ hu)
  have f : s ∈ Wᗮ := Classical.byContradiction fun g => t (Or.inl g)
  have z : relative P W s = 0 := by
    unfold relative
    split
    next h =>
      have g : region P s ≤ Wᗮ := Classical.byContradiction fun l => t (Or.inr ⟨h,l⟩)
      rw [overlap_zero g,zero_div]
    rfl
  rw [ite_eq_right t,z,weight_zero.mpr f]
  simp

end Incidence.Groups

