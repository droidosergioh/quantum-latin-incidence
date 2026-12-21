module

public import Incidence.Neighbors
public import Incidence.Coefficients

/-! # The single-cell marginal and its total over covered cells
The index set is the union of the groups, not the set of groups.
A subspace therefore occurs with multiplicity equal to the size of its group. -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

structure Data (S : Finset E) (P : Finset (Finset E)) (p n γ σ η a θ : ℝ) : Prop where
  cov : Cover S P p γ σ η a
  order : 0 < n
  base : 0 < p
  lower : 0 < σ
  level : 0 < θ
  scale : 15*θ = 4*σ
  tight : Tight S n
  size_eq : size S = n^2

def normal (n : ℝ) (W : Space E) := 1/(n*r W)
def law (n : ℝ) (W : Space E) (s : E) := normal n W * weight W s
def column (n : ℝ) (P : Finset (Finset E)) (s : E) :=
  ∑ x ∈ covered P, law n (region P x) s
def variation (S : Finset E) (n : ℝ) (P : Finset (Finset E)) :=
  ∑ s ∈ S, (column n P s-1)^2
def traceSum (n : ℝ) (P : Finset (Finset E)) (W : Space E) :=
  n * (normal n W * ∑ y ∈ covered P, normal n (region P y) * overlap W (region P y))
def kappa (p : ℝ) (W : Space E) := r W / p
def degree (S : Finset E) (P : Finset (Finset E)) (n p : ℝ) (W : Space E) :=
  size (neighbors S P W) / (n*p)

omit [FiniteDimensional ℂ E] in
theorem Data.r_lower (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    σ*p ≤ r (region P x) := (D.cov.qual hx).rank

omit [FiniteDimensional ℂ E] in
theorem Data.r_pos (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    0 < r (region P x) := (mul_pos D.lower D.base).trans_le (D.r_lower hx)

omit [FiniteDimensional ℂ E] in
theorem Data.k_lower (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    σ ≤ kappa p (region P x) := (le_div_iff₀ D.base).mpr (D.r_lower hx)

omit [FiniteDimensional ℂ E] in
theorem normal_pos (np : 0 < n) (rp : 0 < r W) : 0 < normal n W :=
  one_div_pos.mpr (mul_pos np rp)

theorem law_nonneg (np : 0 < n) (W : Space E) (s : E) : 0 ≤ law n W s := by
  have rw : 0 ≤ r W := Nat.cast_nonneg _
  exact mul_nonneg (by unfold normal; positivity) (weight_nonneg _ _)

theorem Tight.law_sum (t : Tight S n) (np : 0 < n) (rp : 0 < r W) :
    ∑ s ∈ S, law n W s = 1 := by
  simp only [law,←mul_sum,t.weight_sum]
  unfold normal
  field_simp

theorem Data.column_sum (D : Data S P p n γ σ η a θ) :
    ∑ s ∈ S, column n P s = size (covered P) := by
  unfold column
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ covered P, (1:ℝ) :=
      sum_congr rfl fun _ hx => D.tight.law_sum D.order (D.r_pos hx)
    _ = _ := by simp [size]

theorem Data.trace_lower (D : Data S P p n γ σ η a θ) :
    variation S n P + 2*size (covered P) - n^2 ≤
      ∑ x ∈ covered P, traceSum n P (region P x) := by
  have g : (∑ s ∈ S, (column n P s)^2) ≤ ∑ x ∈ covered P, traceSum n P (region P x) := by
    simp only [traceSum,←mul_sum]
    exact D.tight.second_moment (covered P) (region P) (fun u => normal n (region P u))
  have eq : variation S n P = (∑ s ∈ S, (column n P s)^2) -
      2 * size (covered P) + n^2 := by
    unfold variation
    simp only [sub_sq,one_pow,mul_one,sum_add_distrib,sum_sub_distrib,
      ←mul_sum,D.column_sum,sum_const,nsmul_eq_mul]
    rw [←D.size_eq]
  linarith

theorem Tight.neighbor_mass (t : Tight S n) (P : Finset (Finset E)) (W : Space E) :
    n*r W ≤ size (neighbors S P W) := by
  have h : ∑ x ∈ neighbors S P W, weight W x = n*r W := by
    refine (sum_filter_of_ne ?_).trans (t.weight_sum W)
    intro x _ ne
    exact Or.inl (mt weight_zero.mpr ne)
  have f : ∀ x ∈ neighbors S P W, weight W x ≤ 1 :=
    fun x hx => weight_unit _ (t.unit x (mem_filter.mp hx).1)
  have y := sum_le_card_nsmul _ _ _ f
  rw [h] at y
  simpa [size] using y

theorem Data.ratio (D : Data S P p n γ σ η a θ) (hx : x ∈ covered P) :
    σ * (normal n (region P x) * size (neighbors S P (region P x))) ≤
      degree S P n p (region P x) - kappa p (region P x) + σ := by
  let W := region P x
  have f : n*r W ≤ size (neighbors S P W) := D.tight.neighbor_mass P W
  have g : σ*p ≤ r W := D.r_lower hx
  have rp : 0 < r W := D.r_pos hx
  have np := D.order
  have pp := D.base
  change σ * (normal n W * size (neighbors S P W)) ≤ degree S P n p W - kappa p W + σ
  unfold normal degree kappa
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr f)]

end Incidence.Groups

