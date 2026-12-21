module

public import Incidence.Fractions

/-! # Satisfying the scalar tests
A single inverse-cubic sparsity bound suffices at the indicated
codimensions. No unspecified error terms enter the finite proof. -/

@[expose] public section
noncomputable section
namespace Incidence

variable {γ δ c ρ η M σ u α A Z β p X Y : ℝ} {D K T q m : ℕ}

theorem Large.list_cost (l : Large p c η M σ α A Z β) (hb : 0 < β)
    (dim : (D:ℝ) ≤ M*p) : (D:ℝ)*overhead p (β/p) ≤ η*p/4 := by
  have hp := l.base_lt
  have pp := one_pos.trans hp
  have ln := Real.log_pos hp
  have e : Real.log (1/(β/p)) - Real.log p = Real.log (1/β) := by
    rw [show 1/(β/p) = 1/β*p by field_simp,Real.log_mul (by positivity) pp.ne',
      add_sub_cancel_right]
  rw [overhead,e,←mul_div_assoc,div_le_iff₀ ln]
  linarith only [mul_le_mul_of_nonneg_right dim (le_max_right (Real.log (1/β)) 0),
    mul_le_mul_of_nonneg_right l.flag pp.le]

theorem Tuning.schedule (h : Tuning γ δ c ρ η M σ u α A Z β)
    (l : Large p c η M σ α A Z β) (r : Lengths D K T q m p γ δ η M σ)
    (x : 0 < X) (y : 0 < Y) (low : (γ-η)*p ≤ logp p X)
    (high : logp p X ≤ (γ+η)*p) (many : (γ-η)*p ≤ logp p Y) :
    Schedule D K T q m p X Y (c/p) (1/p^3) σ (β/p) (η*p)
      ((δ+10*η)*p) α (Z/p^2) (A/p^2) u := by
  have hp := l.base_lt
  have pp := one_pos.trans hp
  have bp := h.keep
  have lp := h.positive
  have e := h.slack
  have f := h.large
  have d0 := h.defect
  have sm := h.small
  have budget := l.budget
  have rich := l.rich_size lp x low
  have rich' := l.rich_size lp y many
  have top : logp p X ≤ M*p :=
    high.trans (mul_le_mul_of_nonneg_right (by
      linarith only [h.bound,d0] ) pp.le)
  have pay := l.list_cost bp r.dim
  refine ⟨hp,r.ambient,sm,by positivity,?_,by linarith,r.count,r.budget,
    r.timing,?_,by positivity,?_,?_,?_,?_,?_,?_,r.lower.trans
    (add_le_add_left rich _),h.direction l r rich top⟩
  · exact (div_le_one pp).mpr (h.cap.trans hp.le)
  · have c4 := logp_mono hp (by norm_num : (0:ℝ) < 4) l.base
    rw [logp_self hp] at c4
    linarith only [pay,c4,budget]
  · linarith only [rich',r.survive,pay]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left top (by positivity)) ?_
    field_simp
    linarith [h.flag]
  · have p2 : p ≤ p^2 := by simpa using pow_le_pow_right₀ hp.le (by decide : 1 ≤ 2)
    field_simp
    linarith [l.keep,mul_le_mul_of_nonneg_left p2 bp.le]
  · refine le_trans (mul_le_mul_of_nonneg_left top (by positivity)) ?_
    field_simp
    linarith [l.small]
  · have cmp := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left top (show 0 ≤ 1/p^3 by positivity)) (Nat.cast_nonneg D)
    refine cmp.trans ((mul_le_mul_of_nonneg_right r.dim (by positivity)).trans ?_)
    field_simp
    linarith [l.thin]
  · exact lt_of_le_of_lt (add_le_add_left high _) r.upper

end Incidence
