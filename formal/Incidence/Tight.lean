module

public import Incidence.Overlap

/-! # Evaluation on a tight frame of unit vectors -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

structure Tight (S : Finset E) (n : ℝ) : Prop where
  unit : ∀ s ∈ S, ‖s‖ = 1
  total : ∀ x : E, (∑ s ∈ S, proj s x) = (n:ℂ) • x

omit [FiniteDimensional ℂ E] in
theorem inner_proj (x s : E) : ⟪x,proj s x⟫_ℂ = (wt s x : ℂ) := by
  rw [proj,LinearMap.smulRight_apply,innerₛₗ_apply_apply,inner_smul_right,
    ← inner_conj_symm x s,Complex.mul_conj,wt,Complex.sq_norm]

omit [FiniteDimensional ℂ E] in
theorem Tight.sum_wt (t : Tight S n) (x : E) :
    ∑ s ∈ S, wt s x = n*‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [← inner_proj]
  rw [←inner_sum,t.total,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

omit [FiniteDimensional ℂ E] in
theorem Tight.bound (t : Tight S n) : Bound id S n := by
  refine ⟨t.unit,fun x u => ?_⟩
  change (∑ s ∈ S, wt s x) ≤ n
  rw [t.sum_wt,u,one_pow,mul_one]

theorem inner_projection (W : Space E) (x : E) :
    ⟪W.starProjection x,x⟫_ℂ = (weight W x:ℂ) := by
  have g : W.starProjection x ∈ W := (W.orthogonalProjectionOnto x).property
  have eq : ⟪W.starProjection x,W.starProjection x⟫_ℂ = ⟪W.starProjection x,x⟫_ℂ := by
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr g]
  rw [←eq,inner_self_eq_norm_sq_to_K,weight,Complex.ofReal_pow]
  rfl

theorem Tight.weight_sum (t : Tight S n) (W : Space E) :
    ∑ s ∈ S, weight W s = n*r W := by
  simp_rw [weight_axes,wt_symm (axis W _)]
  rw [sum_comm]
  simp_rw [t.sum_wt,axis_unit,one_pow,mul_one]
  simp [r,mul_comm]

theorem Tight.mixed (t : Tight S n) (y : E) (R : Space E) :
    ∑ s ∈ S, ⟪proj y s,R.starProjection s⟫_ℂ = (n:ℂ)*weight R y := by
  calc
    _ = ∑ s ∈ S, ⟪R.starProjection y,proj s y⟫_ℂ := by
      refine sum_congr rfl fun s _ => ?_
      rw [proj,proj,LinearMap.smulRight_apply,LinearMap.smulRight_apply,
        innerₛₗ_apply_apply,innerₛₗ_apply_apply,inner_smul_left,inner_smul_right,
        inner_conj_symm,inner_starProjection_left_eq_right]
    _ = _ := by rw [←inner_sum,t.total,inner_smul_right,inner_projection]

theorem Tight.mixed_sum (t : Tight S n) (W R : Space E) :
    ∑ s ∈ S, ⟪W.starProjection s,R.starProjection s⟫_ℂ = (n:ℂ)*overlap W R := by
  simp_rw [← projection_sum W,sum_inner]
  rw [sum_comm]
  simp_rw [t.mixed]
  rw [←mul_sum,← Complex.ofReal_sum,overlap_symm]
  rfl

end Incidence.Groups
