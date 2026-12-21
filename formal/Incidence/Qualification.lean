module

public import Incidence.Regular

/-! # Conditions on a single group at the prescribed log size -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}

structure Qualified (p γ σ η a : ℝ) (X : Finset E) : Prop where
  live : X.Nonempty
  lo : (γ-η)*p ≤ logp p (size X)
  hi : logp p (size X) ≤ (γ+η)*p
  rank : σ*p ≤ r (sp X)
  sparse : SparseSpan p η X
  escape : ∀ W : Space E, ¬ sp X ≤ W → size (inside X W) ≤ a*size X

/-- All the size assumptions used in trimming a group. -/
structure Budget (p γ σ η a C c : ℝ) : Prop where
  base : 1 < p
  goal : 0 < γ
  weight : 0 < c
  dim : C ≤ p
  light : 1/Real.exp c ≤ a
  thick : 3*Real.log p ≤ c * (η/2*p)
  low : c*C ≤ η*Real.log p
  high : Real.log 2 ≤ η*p*Real.log p
  room : c*C+2 ≤ (γ-σ)*Real.log p

theorem budget (g : 0 < γ) (le : σ < γ) (he : 0 < η) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ p in atTop, Budget p γ σ η a C (1/a) := by
  let c := 1/a
  have hc : 0 < c := by unfold c; positivity
  have h : 0 < c*(η/2)/3 := by positivity
  have bd : 1/Real.exp c ≤ a := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have g1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) ha.le
    have e : a*c = 1 := mul_div_cancel₀ _ ha.ne'
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop C,
    Real.isLittleO_log_id_atTop.bound h, eventual_log (c*C) he,
    eventual_log (Real.log 2) he, eventual_log (c*C+2) (sub_pos.mpr le)]
    with p hp d t l u r
  refine ⟨hp,g,hc,d,bd,?_,l,?_,r⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,abs_of_nonneg (Real.log_nonneg hp.le),
      abs_of_nonneg (zero_le_one.trans hp.le)] at t
    change 3*Real.log p ≤ c * _
    linarith
  · rw [mul_right_comm]
    exact u.trans (le_mul_of_one_le_right (mul_nonneg he.le (Real.log_nonneg hp.le)) hp.le)

theorem qualify (b : Budget p γ σ η a C c) (live : U.Nonempty) (mass : Mass p U)
    (low : γ*p*Real.log p ≤ Real.log (size U)) (cap : r (sp U) ≤ C*p) :
    ∃ X ⊆ U, Qualified p γ σ η a X := by
  have pp := one_pos.trans b.base
  have lp := Real.log_pos b.base
  obtain ⟨Y,yu,yn,yl,yh⟩ := trim live (mul_nonneg (mul_pos b.goal pp).le lp.le) low
  obtain ⟨X,xy,xn,good,xl⟩ := thin yn b.weight.le
  have xu := xy.trans yu
  have dy : r (sp Y) ≤ C*p := (Nat.cast_le.mpr (Submodule.finrank_mono (sp_mono yu))).trans cap
  have dx : r (sp X) ≤ p^2 := by
    have m : r (sp X) ≤ C*p :=
      (Nat.cast_le.mpr (Submodule.finrank_mono (sp_mono xu))).trans cap
    exact m.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right b.dim pp.le)
  have pay : γ*p*Real.log p ≤ Real.log (size X) + c*C*p := by
    linarith [mul_le_mul_of_nonneg_left dy b.weight.le]
  refine ⟨X,xu,xn,?_,?_,?_,good.sparse b.weight b.base b.thick,
    fun _ => good.proper b.weight b.light⟩
  · apply (le_div_iff₀ lp).mpr
    linarith [mul_le_mul_of_nonneg_right b.low pp.le]
  · apply (div_le_iff₀ lp).mpr
    linarith [Real.log_le_log (size_pos xn) (size_mono xy),b.high]
  · have g1 : Real.log p ≤ p := Real.log_le_self pp.le
    apply le_of_mul_le_mul_right _ lp
    linarith [mass.logupper b.base xu dx xn,mul_le_mul_of_nonneg_right b.room pp.le]

end Incidence.Groups
