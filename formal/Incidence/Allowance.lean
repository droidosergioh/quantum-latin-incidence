module

public import Incidence.Extraction

/-! # Explicit uniform logarithmic cost of the marked entry argument -/

@[expose] public section
noncomputable section
namespace Incidence.Support

variable {h x : ℝ} {k : ℕ}

def pool (h : ℝ) := h * (2+Real.log h)
def charge (h : ℝ) := h * (83+Real.log (2+Real.log h))

theorem pool_lower (hh : 1 ≤ h) : 2*h ≤ pool h := by
  unfold pool
  nlinarith [Real.log_nonneg hh]

theorem log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have g := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at g
  linarith

theorem log_square (hh : 1 ≤ h) : (2 + Real.log h)^2 ≤ 4*h := by
  have hp : 0 < h := by linarith
  have f := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at f
  have g : 2 + Real.log h ≤ 2*Real.sqrt h := by linarith
  have a := pow_le_pow_left₀ (show 0 ≤ 2 + Real.log h by linarith [Real.log_nonneg hh]) g 2
  linarith [Real.sq_sqrt hp.le]

theorem stages_upper (hh : 1 ≤ h) (le : Real.log x ≤ 2*Real.log h) :
    stages x ≤ 4*(2+Real.log h) := by
  unfold stages
  rw [←le_sub_iff_add_le',div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith [log_two,mul_le_mul_of_nonneg_right log_two (Real.log_nonneg hh)]

theorem log_bills (hh : 2 ≤ h) (kp : 0 < k) (kh : (k:ℝ) ≤ h) :
    Real.log (k*h) ≤ 2*Real.log h ∧ Real.log (h*(k*h)+1) ≤ 4*Real.log h := by
  have hp : 0 < h := by linarith
  have l : (k:ℝ)*h ≤ h^2 := by rw [pow_two]; gcongr
  have a : h*(k*h) + 1 ≤ h^4 := by
    have d : 1 ≤ h^3 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ h^3 by positivity)]
  constructor
  · have g := Real.log_le_log (by positivity) l
    rw [Real.log_pow] at g
    norm_num at g
    exact g
  · have g := Real.log_le_log (by positivity) a
    rw [Real.log_pow] at g
    norm_num at g
    exact g

theorem cost_upper (hh : 2 ≤ h) (kp : 0 < k) (kh : (k:ℝ) ≤ h) :
    stageCost (k/pool h) h (k*h) ≤ 4*Real.log h + 4*h/(2+Real.log h) := by
  refine add_le_add (log_bills hh kp kh).2 ?_
  have hp : 0 < h := by linarith
  have q : 0 < 2+Real.log h := by linarith [Real.log_nonneg (show 1 ≤ h by linarith)]
  rw [pool]
  field_simp
  linarith

theorem pattern_upper (hh : 1 ≤ h) (kp : 0 < k) (kh : (k:ℝ) ≤ h) :
    patterns k (pool h) ≤ h*(1+Real.log (2+Real.log h)) := by
  have hp : 0 < h := by linarith
  have q := Real.log_nonneg hh
  have kx : 0 < (k:ℝ) := by exact_mod_cast kp
  have l := Real.log_le_sub_one_of_pos (div_pos hp kx)
  have f : (k:ℝ)*Real.log (h/k) ≤ h-k := by
    have g := mul_le_mul_of_nonneg_left l kx.le
    rw [mul_sub,mul_div_cancel₀ _ kx.ne',mul_one] at g
    exact g
  have e : pool h / k = h/k * (2+Real.log h) := by unfold pool; ring
  rw [patterns,e,Real.log_mul (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right kh
    (Real.log_nonneg (show 1 ≤ 2+Real.log h by linarith))]

theorem loss_upper (hh : 2 ≤ h) (kp : 0 < k) (kh : (k:ℝ) ≤ h) :
    loss k (pool h) h ≤ charge h := by
  have hp : 0 < h := by linarith
  have h1 : 1 ≤ h := by linarith
  have r := Real.log_nonneg h1
  have log := (log_bills hh kp kh).1
  have l := stages_upper h1 log
  have pp : 0 < pool h := by linarith [pool_lower h1]
  have low : 0 ≤ stageCost (k/pool h) h (k*h) := stageCost_nonneg
      (by positivity) hp.le (by positivity)
  have g := mul_le_mul l (cost_upper hh kp kh) low (by positivity)
  have f : 4*(2+Real.log h)*(4*h/(2+Real.log h)) = 16*h := by
    have e : 0 < 2+Real.log h := by positivity
    field_simp
    ring
  unfold loss charge
  linarith [Real.log_le_self hp.le,log_square h1,pattern_upper h1 kp kh]

end Incidence.Support
