module

public import Incidence.Families

/-! # Inverting the main inequality and taking the maximum over families -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Filter Finset Module Support
open scoped Classical InnerProductSpace

variable {l ε x p : ℝ} {n k : ℕ}

theorem log_margin (l : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L*Real.exp (-ε) ≤ L-Real.log L-Real.log l := by
  let c := (1-Real.exp (-ε))/2
  have pos : 0 < c := by
    unfold c
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)]
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.isLittleO_log_id_atTop.bound pos,
    eventual_line (Real.log l) pos] with L lg small bound
  rw [Real.norm_eq_abs, Real.norm_eq_abs,id_eq,abs_of_nonneg (Real.log_nonneg lg),
    abs_of_nonneg (zero_le_one.trans lg)] at small
  unfold c at small bound
  linarith

theorem invert (lp : 0 < l) (pp : 0 < p) (e : 0 < ε) (x1 : 1 < x)
    (margin : Real.log x * Real.exp (-ε) ≤ Real.log x - Real.log (Real.log x) - Real.log l)
    (bound : x < l*p*Real.log p) :
    x/(l*p) ≤ Real.log x - Real.log (Real.log x) - Real.log l + ε := by
  let w := x/(l*p)
  have xp := one_pos.trans x1
  have ll := Real.log_pos x1
  have wlog : w + Real.log w < Real.log x - Real.log l := by
    have h : w < Real.log p := (div_lt_iff₀ (mul_pos lp pp)).mpr
      (bound.trans_eq (mul_comm _ _))
    dsimp only [w]
    rw [Real.log_div xp.ne' (mul_pos lp pp).ne',Real.log_mul lp.ne' pp.ne']
    unfold w at h
    linarith
  by_contra! h
  have gt : Real.log x * Real.exp (-ε) < w := by unfold w; linarith
  have larger := Real.log_lt_log (mul_pos ll (Real.exp_pos _)) gt
  rw [Real.log_mul ll.ne' (Real.exp_pos _).ne',Real.log_exp] at larger
  unfold w at *
  linarith

def attainable (n : ℕ) : Set ℕ :=
  {k | k = 0 ∨ ∃ f : Fin k → Cell n → EuclideanSpace ℂ (Fin n), Family f}

def maximumSize (n : ℕ) := sSup (attainable n)

theorem maximum_mem (n : ℕ) : maximumSize n ∈ attainable n := by
  refine Nat.sSup_mem ⟨0,Or.inl rfl⟩ ⟨n-1,?_⟩
  rintro k (rfl | ⟨_,q⟩)
  · exact Nat.zero_le _
  exact q.size_bound

/-- The order bound in the paper. The additive error inside the bracket
can be made smaller than any fixed positive ε, for every l > 1145/1241. -/
theorem maximum_bound (large : 1145/1241 < l) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maximumSize n : ℝ) ≤
      l*((n:ℝ)-1)/Real.log n *
        (Real.log (Real.log n) - Real.log (Real.log (Real.log n)) - Real.log l + ε) := by
  have lt : 0 < l := by linarith
  have h : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    h.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp h).eventually (log_margin l he),family_bound.{0} large]
    with n big ll m cap
  change 1 < (n:ℝ) at big
  change 1 < Real.log n at ll
  change Real.log (Real.log n) * Real.exp (-ε) ≤ Real.log (Real.log n)
    - Real.log (Real.log (Real.log n)) - Real.log l at m
  have logpos := one_pos.trans ll
  have np := sub_pos.mpr big
  have f : 0 < Real.log (Real.log n) - Real.log (Real.log (Real.log n)) - Real.log l + ε :=
    add_pos ((mul_pos (Real.log_pos ll) (Real.exp_pos _)).trans_le m) he
  rcases maximum_mem n with zero | ⟨F,q⟩
  · rw [zero,Nat.cast_zero]
    positivity
  have pp := zero_lt_one.trans_le q.param
  have g := invert lt pp he ll m (cap q)
  have kp := q.k_pos
  unfold parameter at g
  field_simp at g ⊢
  linarith

end Incidence.Arrays
