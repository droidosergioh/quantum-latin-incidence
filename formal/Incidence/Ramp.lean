module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A quadratic allowance before the final pivots
The coefficient 8/3 is charged on extra dimensions. The pre-final
penalty begins with slope zero and reaches slope 8/9.
The late slope 10/7 pays for the independent-pivot estimate. -/

@[expose] public section
noncomputable section
namespace Incidence

def rise (T q t : ℕ) := max ((t:ℝ)+2*q-T) 0
def allowance (T q : ℕ) (σ : ℝ) (t : ℕ) :=
  2 + σ*t + if t < T then 2/9 * rise T q t ^ 2 / q
    else 8/9*q + 10/7*((t:ℝ)-T)
def stepLoss (T q t : ℕ) :=
  if t < T then 4/9 * rise T q t / q else (10:ℝ)/7
def rate (v : ℝ) := (8/3 + v)/2

structure Timing (D T q : ℕ) (e : ℝ) : Prop where
  start : 2*q ≤ T
  stop : D = T+5*q
  count : 1 ≤ q
  room : 4*e ≤ q
  gap : (D:ℝ) + 2*e ≤ 9*q
  unit : 1 ≤ e

variable {T t q l D : ℕ} {σ e : ℝ}

theorem allowance_start (σ : ℝ) (start : 2*q ≤ T) : allowance T q σ 0 = 2 := by
  have r : 2*(q:ℝ) ≤ T := by exact_mod_cast start
  rcases Nat.eq_zero_or_pos T with h|h
  · subst T
    have q0 : q = 0 := by omega
    simp [allowance,q0]
  have zero : rise T q 0 = 0 := max_eq_right (by push_cast; linarith)
  simp [allowance,h,zero]

theorem allowance_late (σ : ℝ) (ht : T ≤ t) :
    allowance T q σ t = 2 + σ*t + (8/9*q+10/7*((t:ℝ)-T)) := by
  rw [allowance,ite_eq_right (not_lt.mpr ht)]

theorem rise_next (T q t : ℕ) :
    2 * rise T q t ≤ rise T q (t+1) ^ 2 - rise T q t ^ 2 := by
  unfold rise
  push_cast
  by_cases pos : 0 ≤ (t:ℝ)+2*q-T
  · rw [max_eq_left pos,max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (le_of_not_ge pos)]
    nlinarith [sq_nonneg (max ((t:ℝ)+1+2*q-T) 0)]

theorem allowance_at (σ : ℝ) (hq : 0 < (q:ℝ)) (he : t ≤ T) :
    allowance T q σ t = 2 + σ*t + 2/9*rise T q t ^ 2 / q := by
  rcases he.eq_or_lt with rfl|e
  · rw [allowance_late σ le_rfl,rise,max_eq_left (by linarith)]
    field_simp
    ring
  rw [allowance,ite_eq_left e]

theorem allowance_step (σ : ℝ) (hq : 0 < (q:ℝ)) (T t : ℕ) :
    allowance T q σ t + σ + stepLoss T q t ≤ allowance T q σ (t+1) := by
  by_cases late : T ≤ t
  · rw [allowance_late σ late,allowance_late σ (show T ≤ t+1 by omega),stepLoss,
        ite_eq_right (not_lt.mpr late)]
    push_cast
    linarith
  have e : t < T := by omega
  rw [allowance_at σ hq e.le,allowance_at σ hq (show t+1 ≤ T by omega),
    stepLoss,ite_eq_left e]
  push_cast
  field_simp
  linarith [rise_next T q t]

theorem step_range (T t : ℕ) (hq : 0 < (q:ℝ)) :
    0 ≤ stepLoss T q t ∧ stepLoss T q t ≤ 10/7 := by
  unfold stepLoss
  split
  next he =>
    have u : rise T q t ≤ (2:ℝ)*q :=
      max_le (by linarith [show (t:ℝ) ≤ T from Nat.cast_le.mpr he.le]) (by positivity)
    have n : 0 ≤ rise T q t := le_max_right _ _
    exact ⟨by positivity,(div_le_iff₀ hq).mpr (by linarith)⟩
  norm_num

theorem early_budget (he : t < T) (hq : 0 < (q:ℝ)) :
    8*(q:ℝ) ≤ 2/9*rise T q t ^ 2 / q +
      rate (stepLoss T q t)*((T:ℝ)+4*q-t) := by
  rw [rate,stepLoss,ite_eq_left he]
  unfold rise
  by_cases pos : 0 ≤ (t:ℝ)+2*q-T
  · rw [max_eq_left pos]
    field_simp
    exact le_of_eq (by ring)
  rw [max_eq_right (le_of_not_ge pos)]
  simp only [sq,mul_zero,zero_div]
  linarith

theorem Timing.budget (h : Timing D T q e) (ht : t < T+q) (hs : 0 < σ) :
    2 + 8*(q:ℝ) ≤ allowance T q σ t + rate (stepLoss T q t)*((D:ℝ)-q-t) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.count
  have eq : (D:ℝ)-q-t = (T:ℝ)+4*q-t := by rw [h.stop]; push_cast; ring
  rw [eq]
  have paid := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) t)
  by_cases he : t < T
  · rw [allowance_at σ hq he.le]
    linarith only [early_budget he hq,paid]
  have upper : (t:ℝ) ≤ T+(q:ℝ) := by exact_mod_cast ht.le
  rw [allowance_late σ (le_of_not_gt he),rate,stepLoss,ite_eq_right he]
  linarith only [paid,upper,hq]

/-- Every space satisfying the closure threshold leaves room for
the submodularity estimate on a proposed enlargement. -/
theorem Timing.small (h : Timing D T q e) (ht : t < T+q) (hs : 0 < σ)
    (wide : l = t ∨ allowance T q σ t + rate (stepLoss T q t)*((l:ℝ)-t) ≤ l+2) :
    (l:ℝ)+q ≤ D-e := by
  have stop : (D:ℝ) = T + 5*(q:ℝ) := by exact_mod_cast h.stop
  have top : (t:ℝ) ≤ T+(q:ℝ) := by exact_mod_cast ht.le
  rcases wide with rfl|w
  · linarith [h.room,h.unit]
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.count
  have rng := step_range T t hq
  have lower : 0 < rate (stepLoss T q t)-1 := by unfold rate; linarith
  have upper : rate (stepLoss T q t)-1 ≤ 2 := by unfold rate; linarith
  have p := mul_le_mul_of_nonneg_right upper (show 0 ≤ e by linarith [h.unit])
  apply le_of_mul_le_mul_left _ lower
  linarith only [h.budget ht hs,w,h.gap,p]

end Incidence
