module

public import Incidence.Criterion

/-! # Measuring sizes in base p
This file converts the finite tests to scalar bounds of controlled
size. The factor p⁴ is a convenient reserve in the rank bound. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module

def logp (p x : ℝ) := Real.log x / Real.log p

variable {p X Y N σ θ b e w α a u z ξ x y : ℝ} {D K l m T q : ℕ}

theorem logp_mono (hp : 1 < p) (pos : 0 < x) (le : x ≤ y) :
    logp p x ≤ logp p y :=
  div_le_div_of_nonneg_right (Real.log_le_log pos le) (Real.log_pos hp).le

theorem logp_le_iff (hp : 1 < p) (x0 : 0 < x) (y0 : 0 < y) :
    logp p x ≤ logp p y ↔ x ≤ y := by
  rw [logp,logp,div_le_div_iff_of_pos_right (Real.log_pos hp),Real.log_le_log_iff x0 y0]

theorem logp_mul (p : ℝ) (x0 : 0 < x) (y0 : 0 < y) :
    logp p (x*y) = logp p x + logp p y := by
  rw [logp,logp,logp,Real.log_mul x0.ne' y0.ne',add_div]

theorem logp_pow (p x : ℝ) (k : ℕ) :
    logp p (x^k) = k * logp p x := by
  rw [logp,Real.log_pow,logp,mul_div_assoc]

theorem logp_self (hp : 1 < p) : logp p p = 1 :=
  div_self (Real.log_pos hp).ne'

theorem logp_cancel (hp : 1 < p) (x : ℝ) :
    logp p x * Real.log p = Real.log x :=
  div_mul_cancel₀ _ (Real.log_pos hp).ne'

theorem logp_positive (hp : 1 < p) (hx : 1 ≤ x) : 0 ≤ logp p x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_pos hp).le

theorem reserve (hp : 1 < p) (pos : 0 < N)
    (margin : (l:ℝ)+m+6 + ((D:ℝ)+l+m)*logp p 2 ≤ logp p N) :
    p^(l+m+2)*p^4 ≤ N ∧ (2:ℝ)^D * (⌈p⌉₊:ℝ)^(l+m)*p^4 ≤ N := by
  have pp := one_pos.trans hp
  have n := logp_positive hp (by norm_num : (1:ℝ) ≤ 2)
  have f : 0 ≤ ((D:ℝ)+l+m)*logp p 2 := by positivity
  have c : (⌈p⌉₊:ℝ) ≤ 2*p := (Nat.ceil_lt_add_one pp.le).le.trans (by linarith)
  constructor
  · rw [←logp_le_iff hp (by positivity) pos,logp_mul _ (by positivity) (by positivity),
      logp_pow,logp_pow,logp_self hp]
    push_cast
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) c (l+m)) (show (0:ℝ) ≤ 2^D by positivity))
    (show 0 ≤ p^4 by positivity)) ?_
  rw [←logp_le_iff hp (by positivity) pos,logp_mul _ (by positivity) (by positivity),
    logp_mul _ (by positivity) (by positivity),logp_pow,logp_pow,logp_pow,
    logp_mul p (by norm_num) pp,logp_self hp]
  push_cast
  linarith

structure Direction (D l m : ℕ) (p X θ σ b α z a u : ℝ) : Prop where
  target : 0 < α
  cap : 2*α ≤ 1
  large : b ≤ α*θ/2
  amount : 0 < z
  slope : 0 ≤ a
  unit : 0 ≤ u
  small : 4 ≤ α*p^4
  rare : logp p X ≤ α*p^4
  rank : 2 ≤ a*p^4
  margin : (l:ℝ)+m+6+((D:ℝ)+l+m)*logp p 2 ≤ logp p (θ*X)
  cost : logp p X + m < (m:ℝ)*u
  triangular : 2 ≤ a*((m:ℝ)*(m+1))
  pairs : a ≤ α/4*z
  loss : 2*α*u + logp p 12 + z * logp p X ≤ σ/2

theorem Direction.apply (hp : 1 < p) (xx : 0 < X) (th : 0 < θ)
    (c : Direction D l m p X θ σ b α z a u) (lo : θ*X ≤ N) (hi : N ≤ X) :
    b*X ≤ α*N/2 ∧ Costs D l m p N σ (α*N) (z*N) a u := by
  have pp := one_pos.trans hp
  have nl := mul_pos th xx
  have non := nl.trans_le lo
  have ratio := logp_mono hp non hi
  have ln := Real.log_pos hp
  have al := c.target
  have zn := c.amount
  have an := c.slope
  obtain ⟨small,rank⟩ := reserve hp nl c.margin
  have r := small.trans lo
  have y := rank.trans lo
  refine ⟨?_,mul_pos al non,?_,mul_pos zn non,an,c.unit,?_,?_,?_,?_,c.triangular,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left lo al.le,mul_le_mul_of_nonneg_right c.large xx.le]
  · linarith [mul_le_mul_of_nonneg_right c.cap non.le]
  · linarith [mul_le_mul_of_nonneg_left r al.le,
      mul_le_mul_of_nonneg_right c.small (show 0 ≤ p^(l+m+2) by positivity)]
  · have h : p^(l+m+2)*logp p N ≤ α*N := by
      linarith [mul_le_mul_of_nonneg_left r al.le,
        mul_le_mul_of_nonneg_left (ratio.trans c.rare) (show 0 ≤ p^(l+m+2) by positivity)]
    rw [←logp_cancel hp N,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h ln.le
  · exact lt_of_le_of_lt (add_le_add_left ratio _) c.cost
  · linarith [mul_le_mul_of_nonneg_left y an,mul_le_mul_of_nonneg_right c.rank
      (show 0 ≤ (2:ℝ)^D * (⌈p⌉₊:ℝ)^(l+m) by positivity)]
  · linarith [mul_le_mul_of_nonneg_right c.pairs (sq_nonneg N)]
  · have v : 2*α*u + logp p 12 + z * logp p N ≤ σ/2 := by
      linarith [c.loss,mul_le_mul_of_nonneg_left ratio zn.le]
    have h := mul_le_mul_of_nonneg_right v (mul_pos non ln).le
    rw [←logp_cancel hp N,←logp_cancel hp 12]
    linarith

end Incidence
