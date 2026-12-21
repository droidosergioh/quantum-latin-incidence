module

public import Incidence.Squeeze

/-! # A common linear transformation for weighted directions
For each precision there is one invertible map. After this map
and unit normalization, every quadratic test obeys the bound. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : ι → E} {A : Finset ι}
    {T : E →ₗ[ℂ] E} {a t ε : ℝ} {w : ι → ℝ}

theorem log_minor (small : t ≤ 1/2) :
    -(t + 2*t^2) ≤ Real.log (1-t) := by
  have p : 0 < 1-t := by linarith
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at z
  have u : (1-t)⁻¹ ≤ 1+t+2*t^2 := by
    rw [←one_div,div_le_iff₀ p]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  linarith

theorem tolerance (ha : 0 ≤ a) (he : 0 < ε) (pos : 0 < t)
    (small : t ≤ 1/2) (fine : (2 + 5*a)*t ≤ ε) {x : ℝ}
    (loss : (2*t-t^2)*x + 2*a*Real.log (1-t) ≤ 2*t^2) :
    x ≤ a+ε := by
  have u := mul_le_mul_of_nonneg_left (log_minor small) ha
  have v := mul_le_mul_of_nonneg_right fine pos.le
  have g : 0 < 2*t-t^2 := by nlinarith
  have z : 0 ≤ (t-t^2)*ε := mul_nonneg (by nlinarith) he.le
  exact (mul_le_mul_iff_right₀ g).mp (by linarith)

theorem scale (ha : 0 ≤ a) (sp : spread A v w a) (weights : ∀ i ∈ A, 0 ≤ w i)
    (nonzero : ∀ i ∈ A, v i ≠ 0) (he : 0 < ε) :
    ∃ T : E →ₗ[ℂ] E, Good T ∧ ∀ x : E, ‖x‖ = 1 →
      ∑ i ∈ A, w i * ‖⟪x,unit (T (v i))⟫_ℂ‖^2 ≤ a+ε := by
  let t := min (1/2:ℝ) (ε/(2+5*a))
  have pos : 0 < t := by unfold t; positivity
  have small : t ≤ 1/2 := min_le_left _ _
  have half : t < 1 := by linarith
  have fine : (2+5*a)*t ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < 2+5*a)).mp (min_le_right _ _)
  obtain ⟨T,ok,h⟩ := stable ha sp (show 0 < t^2 by positivity)
  refine ⟨T,ok,fun x norm => ?_⟩
  have step := h (squeeze x t) (good_squeeze norm pos half)
  rw [squeeze_det norm half] at step
  apply tolerance ha he pos small fine
  have point : (2*t-t^2)*(∑ i ∈ A, w i * ‖⟪x,unit (T (v i))⟫_ℂ‖^2) ≤
      2*(∑ i ∈ A, w i * shrink (squeeze x t) (T (v i))) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have nz : T (v i) ≠ 0 := norm_pos_iff.mp (ok.positive (nonzero i hi))
    have z := mul_le_mul_of_nonneg_left (squeeze_loss norm pos half nz) (weights i hi)
    linarith
  linarith

def energy (A : Finset ι) (v : ι → E) (w : ι → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, w i * w j * ‖⟪v i,v j⟫_ℂ‖^2

theorem scale_energy (ha : 0 ≤ a) (sp : spread A v w a)
    (weights : ∀ i ∈ A, 0 ≤ w i) (tot : ∑ i ∈ A, w i = 1)
    (nonzero : ∀ i ∈ A, v i ≠ 0) (he : 0 < ε) :
    ∃ T : E →ₗ[ℂ] E, Good T ∧
      energy A (fun i => unit (T (v i))) w ≤ a+ε := by
  obtain ⟨T,g,h⟩ := scale ha sp weights nonzero he
  refine ⟨T,g,?_⟩
  have eq : a+ε = ∑ i ∈ A, w i * (a+ε) := by rw [←sum_mul,tot,one_mul]
  rw [eq,energy]
  refine sum_le_sum fun i hi => ?_
  have z := mul_le_mul_of_nonneg_left (h (unit (T (v i))) (unit_norm
    (norm_pos_iff.mp (g.positive (nonzero i hi))))) (weights i hi)
  rw [mul_sum] at z
  simpa only [mul_assoc] using z

end Incidence.Balance
