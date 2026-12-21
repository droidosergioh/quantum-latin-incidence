module

public import Incidence.Units

/-! # Sufficient numerical tests for the finite theorem
X and Y denote the two sizes. The tolerance on sparse subspaces
is ξ times X. All logarithmic sizes now use the same base. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module

def overhead (p b : ℝ) := max (Real.log (1/b) - Real.log p) 0 / Real.log p

structure Schedule (D K T q m : ℕ) (p X Y θ ξ σ b e w α z a u : ℝ) : Prop where
  base : 1 < p
  ambient : (D:ℝ) + K ≤ p^2
  positive : 0 < σ
  keep : 0 < b
  cap : b ≤ 1
  tolerance : 1 ≤ e
  count : 1 ≤ q
  budget : w < q
  timing : Timing D T q e
  list : logp p 4 + (D:ℝ)*overhead p b ≤ e/2
  pos : 0 < θ
  survive : (D:ℝ) + K + 2 - w + (D:ℝ)*overhead p b ≤ logp p (θ * Y)
  fee : 3*b*logp p X < θ*(e/2)
  sparse : ξ ≤ b
  low : ξ*logp p X ≤ σ/2*θ
  thin : (D:ℝ)*(ξ*logp p X) ≤ e*θ
  upper : logp p X + e < 8/9*q + 10/7*((D:ℝ) - T - e)
  lower : (D:ℝ) + e + 2 + σ*((T:ℝ)+q) + (8/9+3/7)*q + 5/3*w ≤ logp p (θ*X) + T
  cost : Direction D (D-q) m p X θ σ b α z a u

variable {p X Y N σ θ b e w α a u z ξ : ℝ} {D K m T q : ℕ}

theorem overhead_cancel (hp : 1 < p) (b : ℝ) :
    overhead p b * Real.log p = max (Real.log (1/b) - Real.log p) 0 :=
  div_mul_cancel₀ _ (Real.log_pos hp).ne'

theorem Schedule.criterion (x : 0 < X) (s : Schedule D K T q m p X Y θ ξ σ b e w α z a u) :
    Criterion D K T q m p X Y θ (ξ*X) σ b e w := by
  have hp := s.base
  have l := Real.log_pos hp
  have d0 : (D:ℝ) ≤ p^2 := by linarith [s.ambient,show 0 ≤ (K:ℝ) from Nat.cast_nonneg _]
  have list := mul_le_mul_of_nonneg_right s.list l.le
  rw [add_mul,mul_assoc,overhead_cancel hp,logp_cancel hp] at list
  refine ⟨⟨hp,d0,s.positive,s.keep,s.cap,s.tolerance,s.count,s.budget,s.timing,list⟩,
    s.pos,s.ambient,?_,?_,mul_le_mul_of_nonneg_right s.sparse x.le,?_,?_,s.upper,s.lower,?_⟩
  · have h := mul_le_mul_of_nonneg_right s.survive l.le
    rw [add_mul,mul_assoc,overhead_cancel hp,logp_cancel hp] at h
    exact h
  · rw [←logp_cancel hp X]
    linarith [mul_lt_mul_of_pos_right s.fee l]
  · rw [←logp_cancel hp X]
    linarith [mul_le_mul_of_nonneg_right s.low (mul_pos x l).le]
  · rw [←logp_cancel hp X]
    linarith [mul_le_mul_of_nonneg_right s.thin (mul_pos x l).le]
  · intro N lo hi
    exact ⟨_,_,_,_,s.cost.apply hp x s.pos lo hi⟩

end Incidence
