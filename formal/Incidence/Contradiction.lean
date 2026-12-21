module

public import Incidence.Slack

/-! # Group extraction and the incidence contradiction in one square -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

universe u
variable {L : E → E → ℝ} {m l : ℝ}

structure Selected (S A : Finset E) (L : E → E → ℝ) (p n m a : ℝ) : Prop where
  row : Small p n a S A
  frame : Tight S n
  cells : size S = n^2
  split : Hyperplanes p S
  total : totalDegree S ≤ (1+a)*n^3*p
  energy : Coupling S L m
  rate : n ≤ m*p

theorem Data.contradiction (D : Data S P p n γ σ η a θ)
    (q : Parameters l γ σ θ a b h c)
    (f : Coupling S L m) (rate : n ≤ m*p)
    (large : θ ≤ (θ-h)/2*σ*p)
    (cap : totalDegree S ≤ (1+a)*n^3*p) (many : (1-a)*n^2 ≤ size (covered P))
    (inc : LowIncidence P p σ θ c) : False := by
  obtain ⟨x,hx,pick⟩ := D.pivot q.fraction q.strict cap many q.penalty q.toll q.room
  let W := region P x
  have nn : 0 ≤ degree S P n p W := div_nonneg (Nat.cast_nonneg _) (mul_pos D.order D.base).le
  have lt : cost S P n p σ θ W < h :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg q.penalty.le nn)) pick
  have bd : b*degree S P n p W ≤ θ := by
    have g : 0 ≤ cost S P n p σ θ W := (D.excess_nn hx).trans (D.cost_lower W)
    exact (le_add_of_nonneg_left g).trans (pick.trans q.gap).le
  exact q.incompatible D.order f.positive D.base rate large (D.r_lower hx)
    (show 0 ≤ size (neighbors S P W) from Nat.cast_nonneg _) bd lt
    (D.marked_pairs f hx) (D.cov.estimate W inc D.base q.incidence)

/-- For each fixed slope above 1145/1241, one fixed slack a works for all large p. -/
theorem one_square (large : 1145/1241 < l) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ p in atTop,
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      {S A : Finset V} {L : V → V → ℝ} {n m : ℝ},
      Selected S A L p n m a → Real.log n < l*p*Real.log p := by
  obtain ⟨γ,σ,θ,a,b,h,c,q⟩ := parameters large
  have pos : 0 < 15*θ/32 := by linarith only [q.level]
  have small : 8*(15*θ/32) < γ := by linarith only [q.scale,q.lower]
  obtain ⟨η,s,cut⟩ := orthogonal_incidence.{u} pos small q.incidence
  have cutCost := eventual_charge (multiplier_pos q.fraction) (sub_pos.mpr q.target)
  have bd := budget (q.positive.trans q.lower) q.lower s q.fraction (multiplier a)
  have power : 0 < (θ-h)/2*σ := mul_pos (div_pos (sub_pos.mpr q.gap) (by norm_num)) q.positive
  refine ⟨a,q.fraction,q.strict,?_⟩
  filter_upwards [cut,cutCost,bd,eventual_line θ power] with p ok fee bounds big
  intro V _ _ _ S A L n m chosen
  by_contra! lower
  have room : γ*p*Real.log p + charge (multiplier a*p) ≤ Real.log n := by linarith
  obtain ⟨P,cov,ms⟩ := chosen.row.cover bounds room chosen.cells
  have d0 : Data S P p n γ σ η a θ :=
    ⟨cov,chosen.row.order,one_pos.trans bounds.base,q.positive,q.level,q.scale,
      chosen.frame,chosen.cells⟩
  refine d0.contradiction q chosen.energy chosen.rate big chosen.total ms ?_
  intro W X hx Y hy fit
  have xs : X ⊆ S := (in_union hx).trans cov.sub
  have ys : Y ⊆ S := (in_union hy).trans cov.sub
  have qual := cov.valid _ hx
  have yq := cov.valid _ hy
  have split : Hyperplanes p X := fun C sub => chosen.split C (sub.trans xs)
  have rank := fit.2.2.trans
    (mul_le_mul_of_nonneg_right (add_le_add q.lower.le (le_refl _)) d0.base.le)
  exact (ok X Y qual.live yq.live (chosen.row.mass.mono xs) (chosen.row.mass.mono ys) split
    qual.sparse qual.lo qual.hi yq.lo rank).le

end Incidence.Groups
