module

public import Incidence.Outside

/-! # The trace bridge for a low-cost pair -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def fits (p σ θ : ℝ) (W R T : Space E) : Prop :=
  ¬ R ≤ Wᗮ ∧ ¬ T ≤ Wᗮ ∧ r R + r (T ⊓ Rᗮ) ≤ (σ+15*θ/32)*p

/-- The order x,y is chosen for the summation convention in perpendicular.
The left set in the geometric estimate contains y, the right set x. -/
def eligible (P : Finset (Finset E)) (p σ θ : ℝ) (W : Space E) (x y : E) : Prop :=
  x ∈ covered P ∧ y ∈ covered P ∧
    fits p σ θ W (region P y) (region P x) ∧ ⟪y,x⟫_ℂ = 0

def pairMark (P : Finset (Finset E)) (p σ θ : ℝ) (W : Space E) (x y : E) : ℝ :=
  if eligible P p σ θ W x y then 1 else 0

def goodCount (S : Finset E) (P : Finset (Finset E)) (p σ θ : ℝ) (W : Space E) :=
  ∑ x ∈ S, ∑ y ∈ S, pairMark P p σ θ W x y

omit [FiniteDimensional ℂ E] in
theorem mark_nn (P : Finset (Finset E)) (p σ θ : ℝ) (W : Space E) (x y : E) :
    0 ≤ pairMark P p σ θ W x y := by unfold pairMark; split <;> norm_num

theorem Data.uncap (D : Data S P p n γ σ η a θ)
    (low : kappa p W ≤ σ+θ) (lt : penalty P p σ θ W x < θ) :
    x ∈ covered P ∧ ¬ region P x ≤ Wᗮ ∧
    p * penalty P p σ θ W x = r (region P x) - overlap W (region P x) := by
  rw [penalty,ite_eq_left low] at lt
  have hx : x ∈ covered P := by
    by_contra ng
    rw [ite_eq_right ng] at lt
    exact (lt_irrefl _ lt)
  rw [ite_eq_left hx] at lt
  have g : kappa p (region P x) - overlap W (region P x)/p < θ := by
    exact (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
  refine ⟨hx,?_,?_⟩
  · intro l
    rw [overlap_zero l,zero_div,sub_zero] at g
    linarith [D.k_lower hx,D.level,D.scale]
  rw [penalty,ite_eq_left low,ite_eq_left hx,min_eq_right g.le,kappa,←sub_div,
    mul_div_cancel₀ _ D.base.ne']

theorem Data.low_price (D : Data S P p n γ σ η a θ)
    (hx : x ∈ covered P) (hy : y ∈ covered P)
    (U : Space E) (below : h + supplement S P n p σ x / 2 + supplement S P n p σ y / 2 < θ)
    (price : h*p = r U - p*σ + (r (region P x)-overlap U (region P x)) +
       (r (region P y)-overlap U (region P y))) :
    r (region P x) + r (region P y ⊓ (region P x)ᗮ) ≤ (σ+15*θ/32)*p := by
  let R := region P x
  let W := region P y
  have x0 := (D.supplement_bounds x).1
  have y0 := (D.supplement_bounds y).1
  have low : h < θ := by linarith only [below,x0,y0]
  have z : 15*θ/32 = σ/8 := by linarith only [D.scale]
  rw [z]
  by_contra! big
  change (σ+σ/8)*p < r R + r (W ⊓ Rᗮ) at big
  have rev : (σ+σ/8)*p < r W + r (R ⊓ Wᗮ) := by rw [← joint_dim]; exact big
  change h*p = r U - p*σ + (r R - overlap U R) + (r W - overlap U W) at price
  have price' : h*p = r U - p*σ + (r W - overlap U W) + (r R - overlap U R) := by
    linarith only [price]
  have above : σ/8 < h := by
    apply lt_of_mul_lt_mul_right _ D.base.le
    linarith only [big,price,overlap_cost U R W]
  have g := D.crossed_charge hx hy above low big
    (D.overlap_gap R W U (D.r_lower hx) big price)
  have f := D.crossed_charge hy hx above low rev
    (D.overlap_gap W R U (D.r_lower hy) rev price')
  have capx : supplement S P n p σ x < 17*σ/60 := by
    linarith only [below,y0,D.scale,above]
  have capy : supplement S P n p σ y < 17*σ/60 := by
    linarith only [below,x0,D.scale,above]
  rw [supplement,ite_eq_left hx] at capx
  rw [supplement,ite_eq_left hy] at capy
  rw [supplement,ite_eq_left hx,
    min_eq_right ((min_lt_iff.mp capx).resolve_left (lt_irrefl _)).le,
    supplement,ite_eq_left hy,
    min_eq_right ((min_lt_iff.mp capy).resolve_left (lt_irrefl _)).le] at below
  linarith only [below,g,f]

theorem Data.eligible_of_low (D : Data S P p n γ σ η a θ)
    {u : E} (hu : u ∈ covered P)
    (lt : pairQ S P n p σ θ (region P u) x y < θ) (orth : ⟪y,x⟫_ℂ = 0) :
    eligible P p σ θ (region P u) x y := by
  let W := region P u
  have xp := D.penalty_nn W x
  have yp := D.penalty_nn W y
  have ep : 0 ≤ excess p σ W := D.excess_nn hu
  have xx := (D.supplement_bounds x).1
  have yy := (D.supplement_bounds y).1
  let h := excess p σ W + penalty P p σ θ W x + penalty P p σ θ W y
  change h + supplement S P n p σ x / 2 + supplement S P n p σ y / 2 < θ at lt
  have z : excess p σ W + penalty P p σ θ W x + penalty P p σ θ W y < θ := by
    change h < θ
    linarith only [xx,yy,lt]
  have low : kappa p W ≤ σ+θ := by unfold excess at *; linarith
  obtain ⟨xc,xh,xe⟩ := D.uncap (x:=x) low (by linarith)
  obtain ⟨yc,yh,ye⟩ := D.uncap (x:=y) low (by linarith)
  refine ⟨xc,yc,⟨yh,xh,?_⟩,orth⟩
  have f : p*excess p σ W = r W - p*σ := by
    rw [excess,kappa,mul_sub,mul_div_cancel₀ _ D.base.ne']
  rw [joint_dim]
  apply D.low_price xc yc W lt
  unfold h
  linarith only [xe,ye,f]

end Incidence.Groups

