module

public import Incidence.Lengths

/-! # The early pivots with explicit light fractions
The rank slope and the exceptional-pair threshold both have
order p⁻². All integer roundings were done in Lengths. -/

@[expose] public section
noncomputable section
namespace Incidence

variable {γ δ c ρ η M σ u α A Z β p X : ℝ} {D K T q m : ℕ}

theorem Large.base_lt (l : Large p c η M σ α A Z β) : 1 < p := by linarith [l.base]

theorem Large.rich_size (l : Large p c η M σ α A Z β) (hc : 0 < c)
    (x : 0 < X) (low : (γ-η)*p ≤ logp p X) :
    (γ-2*η)*p ≤ logp p (c/p*X) := by
  have hp := l.base_lt
  have pp := one_pos.trans hp
  have cmp := logp_mono hp one_pos l.density
  rw [logp_mul p hc pp,logp_self hp] at cmp
  rw [logp_mul p (div_pos hc pp) x]
  unfold logp at *
  rw [Real.log_div hc.ne' pp.ne',sub_div,
    show Real.log p / Real.log p = 1 from logp_self hp]
  simp only [Real.log_one,zero_div] at cmp
  linarith [l.budget]

theorem Tuning.direction (h : Tuning γ δ c ρ η M σ u α A Z β)
    (l : Large p c η M σ α A Z β) (r : Lengths D K T q m p γ δ η M σ)
    (lo : (γ-2*η)*p ≤ logp p (c/p*X)) (hi : logp p X ≤ M*p) :
    Direction D (D-q) m p X (c/p) σ (β/p) α (Z/p^2) (A/p^2) u := by
  have hp := l.base_lt
  have pp := one_pos.trans hp
  have zp := h.nonzero
  have ap := h.rank
  have ln := Real.log_pos hp
  have p2 : p ≤ p^2 := by simpa using pow_le_pow_right₀ hp.le (by decide : 1 ≤ 2)
  have th : 0 ≤ α := h.take.le
  have s : 0 < η := h.slack
  have um : 0 ≤ u-2 := by
    by_contra! less
    have := mul_neg_of_neg_of_pos less (show 0 < 10*η by positivity)
    linarith [h.cost,h.large]
  have sp := h.small
  refine ⟨h.take,h.fraction,?_,by positivity,by positivity,by linarith [h.charge],
     ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith [h.retain]
  · exact l.target.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hp.le (by decide : 1 ≤ 4)) th)
  · refine hi.trans ?_
    have h1 := mul_le_mul_of_nonneg_right l.rare pp.le
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.le (by decide : 2 ≤ 4)) th
    linarith
  · rw [show A/p^2*p^4 = A*p^2 by field_simp]
    exact l.rank.trans (mul_le_mul_of_nonneg_left p2 ap.le)
  · have cmp : 2*M*logp p 2 ≤ η := by
      rw [logp,←mul_div_assoc,div_le_iff₀ ln]
      exact l.line
    have sum : (D:ℝ)+((D-q:ℕ):ℝ)+m ≤ 2*M*p := by linarith [r.dim,r.space]
    have s1 := mul_le_mul_of_nonneg_right sum (logp_positive hp (by norm_num : (1:ℝ) ≤ 2))
    have s2 := mul_le_mul_of_nonneg_right cmp pp.le
    linarith only [s1,s2,r.available,lo]
  · have mpos : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) r.cost
    have v := mul_le_mul_of_nonneg_left r.cost um
    linarith only [v,hi,mpos,congrArg (fun x : ℝ => x*p) h.cost]
  · have prod : (10*η*p)^2 ≤ (m:ℝ)*(m+1) :=
      by nlinarith [pow_le_pow_left₀ (show 0 ≤ 10*η*p by positivity) r.cost 2]
    have e : A/p^2*(10*η*p)^2 = A*(10*η)^2 := by field_simp
    exact (h.triangular.trans_eq e.symm).trans (mul_le_mul_of_nonneg_left prod (by positivity))
  · field_simp
    linarith [h.pair]
  · have s1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ Z/p^2 by positivity)
    have s2 : Z/p^2*(M*p) ≤ σ/8 := by field_simp; linarith [l.loss]
    have s3 : logp p 12 ≤ σ/8 := (div_le_iff₀ ln).mpr l.fixed
    linarith only [s1,s2,s3,h.weight,sp]

end Incidence
