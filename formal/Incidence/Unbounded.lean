module

public import Incidence.Contradiction

/-! # A crude inequality forcing p to diverge -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

theorem Small.crude (s : Small p n (1/2) S A) (cells : size S = n^2) :
    Real.log n ≤ 5100*p^2 := by
  have hp := s.parameter
  have pp := zero_lt_one.trans_le hp
  have g : (1:ℝ)/2*n^2 ≤ size S := by rw [cells]; nlinarith
  obtain ⟨V,vs,live,rank,lg⟩ := s.extract Subset.rfl g
  have e : multiplier (1/2) = 40 := by unfold multiplier; norm_num
  rw [e] at rank lg
  have mass := s.mass.sp_bound vs
  have rp : 0 < r (sp V) := pos_of_mul_pos_left ((size_pos live).trans_le mass)
    (pow_nonneg pp.le _)
  have f := Real.log_le_log (size_pos live) mass
  rw [Real.log_mul rp.ne' (by positivity),Real.log_pow] at f
  have d1 : ((d (sp V)-1:ℕ):ℝ) ≤ 40*p :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans rank
  have g1 := mul_le_mul d1 (Real.log_le_self pp.le) (Real.log_nonneg hp) (by positivity)
  have dim := (Real.log_le_self rp.le).trans rank
  have cv : charge (40*p) ≤ 40*p*(85+40*p) := by
    have low : 1 ≤ 40*p := by linarith
    have l := Real.log_nonneg low
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.log_le_self (show 0 ≤ 2+Real.log (40*p) by linarith),
      Real.log_le_self (show 0 ≤ 40*p by positivity)]
  linarith [mul_le_mul_of_nonneg_left hp pp.le]

theorem force_parameter (P : ℝ) :
    ∀ᶠ n in atTop, ∀ p : ℝ, 1 ≤ p → Real.log n ≤ 5100*p^2 → P ≤ p := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (5100*P^2))]
    with n large
  intro p hp le
  by_contra! h
  have e : p^2 ≤ P^2 := pow_le_pow_left₀ (by linarith) h.le 2
  linarith

end Incidence.Groups
