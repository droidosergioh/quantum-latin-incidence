module

public import Incidence.Potential
public import Mathlib.LinearAlgebra.Transvection.Basic

/-! # A rank-one test for the contraction potential -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} {t : ℝ}

def squeeze (x : E) (t : ℝ) : E →ₗ[ℂ] E :=
  LinearMap.transvection (innerₛₗ ℂ x) ((-(t:ℂ)) • x)

theorem squeeze_apply (x y : E) (t : ℝ) :
    squeeze x t y = y - ((t:ℂ)*⟪x,y⟫_ℂ) • x := by
  rw [squeeze,LinearMap.transvection.apply,innerₛₗ_apply_apply,smul_smul,mul_neg,
    mul_comm,neg_smul,sub_eq_add_neg]

theorem squeeze_norm (hx : ‖x‖ = 1) (ht : 0 ≤ t) (y : E) :
    ‖squeeze x t y‖^2 = ‖y‖^2 - (2*t-t^2)*‖⟪x,y⟫_ℂ‖^2 := by
  have eq : ⟪y, ((t:ℂ)*⟪x,y⟫_ℂ) • x⟫_ℂ = ↑(t*‖⟪x,y⟫_ℂ‖^2) := by
    rw [inner_smul_right,← inner_conj_symm y x,mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rw [squeeze_apply,norm_sub_sq (𝕜 := ℂ),eq,norm_smul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,hx]
  change ‖y‖^2 - 2*Complex.re (↑(t*‖⟪x,y⟫_ℂ‖^2)) + _ = _
  rw [Complex.ofReal_re]
  ring

def unit (y : E) := ((‖y‖:ℂ)⁻¹) • y

theorem unit_norm (hy : y ≠ 0) : ‖unit y‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg y),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem unit_inner (x y : E) :
    ‖⟪x,unit y⟫_ℂ‖^2 = ‖⟪x,y⟫_ℂ‖^2 / ‖y‖^2 := by
  rw [unit,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y),mul_comm,←div_eq_mul_inv,div_pow]

variable [FiniteDimensional ℂ E]

theorem squeeze_det (hx : ‖x‖ = 1) (ht : t < 1) :
    ‖(squeeze x t).det‖ = 1-t := by
  rw [squeeze,LinearMap.transvection.det,innerₛₗ_apply_apply,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hx]
  have z : (1:ℂ) + -(t:ℂ)*((RCLike.ofReal (1:ℝ))^2) = ↑(1-t) := by
    simp [sub_eq_add_neg]
  rw [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]

theorem good_squeeze (hx : ‖x‖ = 1) (ht : 0 < t) (small : t < 1) :
    Good (squeeze x t) := by
  refine ⟨norm_pos_iff.mp (by rw [squeeze_det hx small]; linarith),fun y => ?_⟩
  have h : ‖squeeze x t y‖^2 ≤ ‖y‖^2 := by
    rw [squeeze_norm hx ht.le]
    exact sub_le_self _ (mul_nonneg (by nlinarith) (sq_nonneg _))
  nlinarith [norm_nonneg y]

theorem squeeze_loss (hx : ‖x‖ = 1) (ht : 0 < t) (small : t < 1) (hy : y ≠ 0) :
    (2*t-t^2)*‖⟪x,unit y⟫_ℂ‖^2 ≤ 2*shrink (squeeze x t) y := by
  have py := norm_pos_iff.mpr hy
  have qy := (good_squeeze hx ht small).positive hy
  have z := Real.log_le_sub_one_of_pos
    (div_pos (pow_pos qy 2) (pow_pos py 2))
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at z
  push_cast at z
  rw [squeeze_norm hx ht.le,sub_div,div_self (by positivity),mul_div_assoc] at z
  rw [shrink,unit_inner]
  linarith

end Incidence.Balance
