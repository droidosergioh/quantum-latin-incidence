module

public import Incidence.Aggregate

/-! # The pair weights, their marginal, and the expected cost
No independence of the two coordinates is asserted. We work with
the unnormalised mass n m k², where m is the number of other coordinates. -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

variable {L : E → E → ℝ} {m : ℝ}

structure Coupling (S : Finset E) (L : E → E → ℝ) (m : ℝ) : Prop where
  positive : 0 < m
  nn : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ L s t
  symm : ∀ s ∈ S, ∀ t ∈ S, L s t = L t s
  diag : ∀ s ∈ S, L s s = m
  off : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → L s t ≤ 1
  support : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ⟪t,s⟫_ℂ ≠ 0 → L s t = 0
  energy : ∀ s ∈ S, ∀ W : Space E, ∑ t ∈ S, L s t * weight W t = m*r W

def joint (L : E → E → ℝ) (W : Space E) (s t : E) :=
  weight W s * (L s t * weight W t)

def scalePair (n m : ℝ) (W : Space E) := n*m*r W^2

def pairQ (S : Finset E) (P : Finset (Finset E)) (n p σ θ : ℝ) (W : Space E) (s t : E) :=
  excess p σ W + penalty P p σ θ W s + penalty P p σ θ W t +
    supplement S P n p σ s / 2 + supplement S P n p σ t / 2

theorem Coupling.joint_nn (f : Coupling S L m) (W : Space E) (hs : x ∈ S) (ht : y ∈ S) :
    0 ≤ joint L W x y := mul_nonneg (weight_nonneg _ _)
      (mul_nonneg (f.nn _ hs _ ht) (weight_nonneg _ _))

theorem Coupling.joint_symm (f : Coupling S L m) (W : Space E) (hs : x ∈ S) (ht : y ∈ S) :
    joint L W x y = joint L W y x := by
  rw [joint,joint,f.symm _ hs _ ht]
  ring

theorem Coupling.marginal (f : Coupling S L m) (np : 0 < n) (rp : 0 < r W)
    (hs : x ∈ S) :
    ∑ y ∈ S, joint L W x y = scalePair n m W * law n W x := by
  simp only [joint,←mul_sum,f.energy _ hs W,scalePair,law,normal]
  field_simp

theorem Coupling.total (f : Coupling S L m) (t : Tight S n) (np : 0 < n) (rp : 0 < r W) :
    ∑ x ∈ S, ∑ y ∈ S, joint L W x y = scalePair n m W := by
  calc
    _ = ∑ x ∈ S, scalePair n m W * law n W x :=
      sum_congr rfl fun _ hx => f.marginal np rp hx
    _ = _ := by rw [←mul_sum,t.law_sum np rp,mul_one]

theorem Coupling.average (f : Coupling S L m) (np : 0 < n) (rp : 0 < r W) (q : E → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, q x * joint L W x y =
      scalePair n m W * ∑ x ∈ S, law n W x * q x := by
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [←mul_sum,f.marginal np rp hx]
  ring

theorem Coupling.average_right (f : Coupling S L m) (np : 0 < n) (rp : 0 < r W) (q : E → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, q y * joint L W x y =
      scalePair n m W * ∑ x ∈ S, law n W x * q x := by
  rw [sum_comm,← f.average np rp q]
  exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => by rw [f.joint_symm W hx hy]

theorem Coupling.cost (f : Coupling S L m) (t : Tight S n) (np : 0 < n) (rp : 0 < r W)
    (P : Finset (Finset E)) (p σ θ : ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, pairQ S P n p σ θ W x y * joint L W x y =
      scalePair n m W * Groups.cost S P n p σ θ W := by
  simp only [pairQ,add_mul,sum_add_distrib]
  rw [f.average np rp (penalty P p σ θ W),f.average_right np rp (penalty P p σ θ W),
    f.average np rp (fun z => supplement S P n p σ z / 2),
    f.average_right np rp (fun z => supplement S P n p σ z / 2)]
  simp_rw [←mul_sum,f.total t np rp]
  unfold Groups.cost averageQ averageB
  simp_rw [←mul_div_assoc,← sum_div]
  ring

end Incidence.Groups

