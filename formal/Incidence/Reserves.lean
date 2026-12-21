module

public import Incidence.Allowance
public import Incidence.Asymptotic

/-! # The uniform asymptotic cost and a finite marked-cell bound -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Filter Finset Balance
open scoped Classical

variable {c ε h p : ℝ}

theorem eventual_line (x : ℝ) (hc : 0 < c) : ∀ᶠ p in atTop, x ≤ c*p :=
  (eventually_ge_atTop (x/c)).mono fun _ e => by rw [mul_comm]; exact (div_le_iff₀ hc).mp e

theorem eventual_log (x : ℝ) (hc : 0 < c) : ∀ᶠ p in atTop, x ≤ c*Real.log p :=
  Real.tendsto_log_atTop.eventually (eventual_line x hc)

theorem eventual_charge (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ p in atTop, charge (c*p) ≤ ε*p*Real.log p := by
  let z := ε/(4*c)
  have hz : 0 < z := by unfold z; positivity
  have large : Tendsto (fun p : ℝ => 2+Real.log (c*p)) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventual_line 2 hc,Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (u-2-Real.log c))] with p b g
    have pp : 0 < p := pos_of_mul_pos_right (show 0 < c*p by linarith) hc.le
    rw [Real.log_mul hc.ne' pp.ne']
    linarith
  filter_upwards [eventual_line 2 hc,large.eventually (eventually_ge_atTop 1),
    large.eventually (Real.isLittleO_log_id_atTop.bound hz),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2+Real.log c)),
    eventual_log 83 (show 0 < 2*z by positivity)] with p cp pos f q r
  have pp : 0 < p := pos_of_mul_pos_right (show 0 < c*p by linarith) hc.le
  have up : 2+Real.log (c*p) ≤ 2*Real.log p := by
    rw [Real.log_mul hc.ne' pp.ne']; linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (Real.log_nonneg pos),
    abs_of_nonneg (zero_le_one.trans pos)] at f
  have cmp : 83 + Real.log (2+Real.log (c*p)) ≤ 4*z*Real.log p := by
    linarith [mul_le_mul_of_nonneg_left up hz.le]
  refine (mul_le_mul_of_nonneg_left cmp (mul_pos hc pp).le).trans_eq ?_
  unfold z
  field_simp

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : ι → E} {S : Finset ι}
    {A : Finset E} {k : ℕ} {n : ℝ}

theorem marked_bound (ref : Reference A) (bb : Bound v S n) (np : 0 < n)
    (hh : 2 ≤ h) (kp : 0 < k) (kh : (k:ℝ) ≤ h)
    (small : 2*n*(rankOf (matrices v) S:ℝ) < h * size S)
    (cap : ∀ i ∈ S, (supp v A i).card ≤ k) :
    ∃ V ⊆ S, V.Nonempty ∧ rankOf v V ≤ k ∧
        (∀ x ∈ V, ∀ y ∈ V, supp v A x = supp v A y) ∧
        Real.log n ≤ Real.log (size V) + charge h := by
  have kb : 2*(k:ℝ) ≤ pool h := by linarith [pool_lower (show 1 ≤ h by linarith)]
  obtain ⟨V,sub,live,rank,uniform,lg⟩ := marked ref bb np (by linarith) kp kb small cap
  exact ⟨V,sub,live,rank,uniform,lg.trans (add_le_add (le_refl _) (loss_upper hh kp kh))⟩

end Incidence.Support
