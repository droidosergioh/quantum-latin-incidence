module

public import Incidence.Scaling
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Weighted overlap in at most three dimensions
The sum runs over ordered pairs, including the diagonal.
Subtract a scalar identity before taking the trace of the square. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical InnerProductSpace ComplexConjugate

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {A : Finset ι} {w : ι → ℝ}

def proj (x : E) := (innerₛₗ ℂ x).smulRight x
def frame (A : Finset ι) (v : ι → E) (w : ι → ℝ) :=
  ∑ i ∈ A, (w i:ℂ) • proj (v i)

theorem proj_symm (x : E) : (proj x).IsSymmetric := by
  intro y z
  simp only [proj,LinearMap.smulRight_apply,innerₛₗ_apply_apply,
    inner_smul_left,inner_smul_right,inner_conj_symm]
  ring

theorem frame_symm (A : Finset ι) (v : ι → E) (w : ι → ℝ) :
    (frame A v w).IsSymmetric := by
  induction A using Finset.induction_on with
  | empty => intro x y; simp [frame]
  | @insert i S hi ih =>
    rw [frame,sum_insert hi]
    exact (LinearMap.IsSymmetric.smul (by simp : conj (w i:ℂ) = w i) (proj_symm _)).add ih

variable [FiniteDimensional ℂ E]

theorem proj_trace (x : E) : LinearMap.trace ℂ E (proj x) = ↑(‖x‖^2) := by
  rw [proj,LinearMap.trace_smulRight,innerₛₗ_apply_apply,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

theorem prod_trace (x y : E) :
    LinearMap.trace ℂ E (proj x * proj y) = ↑(‖⟪x,y⟫_ℂ‖^2) := by
  have eq : proj x * proj y = (innerₛₗ ℂ y).smulRight (proj x y) := by
    ext z
    rw [mul_apply_eq_comp,LinearMap.smulRight_apply,show proj y z = (innerₛₗ ℂ y) z • y by rfl,map_smul]
  rw [eq,LinearMap.trace_smulRight,innerₛₗ_apply_apply,proj,LinearMap.smulRight_apply,
    innerₛₗ_apply_apply,inner_smul_right,←inner_conj_symm y x,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem frame_trace (on : ∀ i ∈ A, ‖v i‖ = 1) :
    LinearMap.trace ℂ E (frame A v w) = ↑(∑ i ∈ A, w i) := by
  rw [frame,map_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun i hi => by rw [map_smul,proj_trace,on i hi]; simp

theorem frame_square (A : Finset ι) (v : ι → E) (w : ι → ℝ) :
    LinearMap.trace ℂ E (frame A v w * frame A v w) = ↑(energy A v w) := by
  rw [frame,sum_mul,map_sum,energy,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,map_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,prod_trace,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem positive_square {T : E →ₗ[ℂ] E} (s : T.IsSymmetric) :
    0 ≤ (LinearMap.trace ℂ E (T*T)).re := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E),Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [mul_apply_eq_comp,←s,inner_self_eq_norm_sq_to_K]
  change 0 ≤ Complex.re ((↑‖_‖ : ℂ)^2)
  rw [←Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

theorem centered (A : Finset ι) (v : ι → E) (w : ι → ℝ)
    (on : ∀ i ∈ A, ‖v i‖ = 1) (c : ℝ) :
    0 ≤ energy A v w - 2*c*(∑ i ∈ A, w i) + (finrank ℂ E:ℝ)*c^2 := by
  have one : (1 : E →ₗ[ℂ] E).IsSymmetric := LinearMap.IsSymmetric.id
  have s := (frame_symm A v w).sub (LinearMap.IsSymmetric.smul (by simp : conj (c:ℂ) = c) one)
  have h := positive_square s
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    one_mul,one_mul,mul_one,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,
    frame_square,frame_trace on,LinearMap.trace_one] at h
  simp only [smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im] at h
  linarith

theorem frame_lower (A : Finset ι) (v : ι → E) (w : ι → ℝ)
    (on : ∀ i ∈ A, ‖v i‖ = 1) (low : finrank ℂ E ≤ 3) :
    (∑ i ∈ A, w i)^2 / 3 ≤ energy A v w := by
  have z := centered A v w on ((∑ i ∈ A, w i)/3)
  have l : (finrank ℂ E:ℝ) ≤ 3 := by exact_mod_cast low
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (∑ i ∈ A, w i))]

end Incidence.Balance
