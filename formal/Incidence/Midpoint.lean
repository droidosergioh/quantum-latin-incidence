module

public import Incidence.Tight

/-! # A sharp bound for the joint overlap of two subspaces with a third -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Finset E} {n : ℝ}

theorem joint_dim_le (P Q : Space E) : r P + r (Q ⊓ Pᗮ) ≤ r Q + r (P ⊓ Qᗮ) := by
  have sub : (Q ⊔ Pᗮ)ᗮ ≤ P ⊓ Qᗮ :=
    le_inf (by simpa only [orthogonal_orthogonal] using
      (orthogonal_le (show Pᗮ ≤ Q ⊔ Pᗮ from le_sup_right))) (orthogonal_le le_sup_left)
  have f := finrank_mono sub
  have g : d P + d (Q ⊓ Pᗮ) ≤ d Q + d (P ⊓ Qᗮ) := by
    unfold d
    have a := finrank_sup_add_finrank_inf_eq Q Pᗮ
    have b := P.finrank_add_finrank_orthogonal
    have c := (Q ⊔ Pᗮ).finrank_add_finrank_orthogonal
    omega
  exact_mod_cast g

theorem joint_dim (P Q : Space E) : r P + r (Q ⊓ Pᗮ) = r Q + r (P ⊓ Qᗮ) :=
  le_antisymm (joint_dim_le P Q) (joint_dim_le Q P)

/-- Twice the residual from the midpoint of two projections. -/
def residual (P Q U : Space E) (x : E) :=
  (P.starProjection x + Q.starProjection x) - (U.starProjection x + U.starProjection x)

theorem residual_swap (P Q U : Space E) (x : E) : residual P Q U x = residual Q P U x :=
  by rw [residual,residual,add_comm (P.starProjection x)]

theorem residual_self (P Q U : Space E) (x y : E) :
    ⟪x,residual P Q U y⟫_ℂ = ⟪residual P Q U x,y⟫_ℂ := by
  simp only [residual,inner_sub_right,inner_sub_left,inner_add_right,inner_add_left,
    inner_starProjection_left_eq_right]

theorem residual_kernel (P Q U : Space E) {x : E} (hx : x ∈ P ⊓ Qᗮ) :
    ‖residual P Q U x‖^2 = ‖x‖^2 := by
  have a : P.starProjection x = x := starProjection_eq_self_iff.mpr hx.1
  have b : Q.starProjection x = 0 := (starProjection_apply_eq_zero_iff Q).mpr hx.2
  rw [residual,a,b,add_zero,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),
    norm_add_sq (𝕜 := ℂ),inner_add_left,inner_projection,
    inner_self_eq_norm_sq_to_K]
  change ‖U.starProjection x‖^2 + 2 * ((↑‖U.starProjection x‖:ℂ)^2).re +
    ‖U.starProjection x‖^2 - 2 * ((↑(weight U x):ℂ) + ↑(weight U x)).re + ‖x‖^2 = _
  rw [←Complex.ofReal_pow,Complex.ofReal_re,Complex.add_re,Complex.ofReal_re]
  unfold weight
  ring

theorem Tight.residual_weight (t : Tight S n) (P Q U : Space E) :
    ∑ x ∈ S, weight (P ⊓ Qᗮ) (residual P Q U x) = n*r (P ⊓ Qᗮ) := by
  simp_rw [weight_axes,wt,residual_self]
  rw [sum_comm]
  change ∑ i, ∑ x ∈ S, wt (residual P Q U (axis (P ⊓ Qᗮ) i)) x = _
  simp_rw [wt_symm (residual _ _ _ _),t.sum_wt,residual_kernel _ _ _ (axis_mem _ _),
    axis_unit,one_pow,mul_one]
  simp [r,mul_comm]

theorem Tight.residual_lower (t : Tight S n) (P Q U : Space E) :
    n*r (P ⊓ Qᗮ) + n*r (Q ⊓ Pᗮ) ≤ ∑ x ∈ S, ‖residual P Q U x‖^2 := by
  rw [←t.residual_weight P Q U,←t.residual_weight Q P U,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [residual_swap Q P U]
  have sub : Q ⊓ Pᗮ ≤ (P ⊓ Qᗮ)ᗮ :=
    le_trans inf_le_right (orthogonal_le inf_le_left)
  exact (add_le_add_right (weight_mono sub (residual P Q U x)) _).trans_eq
    (norm_sq_eq_add_norm_sq_starProjection _ _).symm

theorem Tight.real_mixed (t : Tight S n) (P Q : Space E) :
    ∑ x ∈ S, RCLike.re ⟪P.starProjection x,Q.starProjection x⟫_ℂ = n*overlap P Q := by
  change ∑ x ∈ S, (⟪P.starProjection x,Q.starProjection x⟫_ℂ).re = _
  rw [← Complex.re_sum, t.mixed_sum,← Complex.ofReal_mul,Complex.ofReal_re]

theorem residual_expand (P Q U : Space E) (x : E) :
    ‖residual P Q U x‖^2 = weight P x +
      2 * RCLike.re ⟪P.starProjection x,Q.starProjection x⟫_ℂ + weight Q x -
      4 * (RCLike.re ⟪P.starProjection x,U.starProjection x⟫_ℂ +
        RCLike.re ⟪Q.starProjection x,U.starProjection x⟫_ℂ) + 4 * weight U x := by
  rw [residual,norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),
    norm_add_sq (𝕜 := ℂ),inner_self_eq_norm_sq_to_K,
    inner_add_left,inner_add_right,inner_add_right]
  simp only [map_add,←RCLike.ofReal_pow,RCLike.ofReal_re,weight]
  ring

theorem Tight.residual_total (t : Tight S n) (P Q U : Space E) :
    ∑ x ∈ S, ‖residual P Q U x‖^2 =
    n * (r P + 2*overlap P Q + r Q - 4*(overlap P U + overlap Q U) + 4*r U) := by
  simp_rw [residual_expand]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,t.weight_sum,t.real_mixed]
  ring

/-- The extra penalty is the difference between rank and overlap. -/
theorem Tight.joint (t : Tight S n) (hn : 0 < n) (U P Q : Space E) :
    2 * (overlap U P + overlap U Q - r U) ≤ r Q - r (Q ⊓ Pᗮ) + overlap P Q := by
  have g := t.residual_lower P Q U
  rw [t.residual_total,← mul_add] at g
  have f := le_of_mul_le_mul_left g hn
  rw [overlap_symm U,overlap_symm U]
  linarith [joint_dim P Q]

end Incidence.Groups
