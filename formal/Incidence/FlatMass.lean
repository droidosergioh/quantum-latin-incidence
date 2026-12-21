module

public import Incidence.Compression

/-! # The subspace mass bound, by induction from distinct rays -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Filter Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}
variable {L : E → E → ℝ} {m : ℝ} {C₀ : Finset E}

theorem point_rank (t : Tight S n) (sub : C₀ ⊆ S) (hx : x ∈ C₀) :
    1 ≤ d (sp C₀) := by
  have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [t.unit _ (sub hx)]; norm_num)
  rw [←finrank_span_singleton (K:=ℂ) ne]
  exact Submodule.finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_sp hx))

theorem dim_two (t : Tight S n) (sub : C₀ ⊆ S) (dist : Distinct S) (many : 1 < C₀.card) :
    2 ≤ d (sp C₀) := by
  by_contra! h
  have g : C₀.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => dist x (sub hx) y (sub hy) ?_
    have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [t.unit _ (sub hx)]; norm_num)
    have eq : ℂ ∙ x = sp C₀ := by
      refine Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
        (mem_sp hx)) ?_
      rw [finrank_span_singleton ne]
      change 1 = d (sp C₀)
      have := point_rank t sub hx
      omega
    rw [eq]
    exact mem_sp hy
  omega

theorem hyperplanes (t : Tight S n) (f : Coupling S L m) (np : 0 < n)
    (pp : 1 ≤ p) (rate : n ≤ m*p) (dist : Distinct S) : Hyperplanes p S := by
  intro X sub big
  have r2 := dim_two t sub dist big
  have e : 2 ≤ r (sp X) := by exact_mod_cast r2
  obtain ⟨z,small,g⟩ := balanced_cut t f np pp rate sub r2
  refine ⟨z,small,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < r (sp X) by linarith)
  have f1 := mul_le_mul_of_nonneg_right e (show 0 ≤ size X from Nat.cast_nonneg _)
  linarith

theorem mass_step {j : ℕ} (hj : 2 ≤ j) (pp : 1 ≤ p)
    (cut : ((j:ℝ)-1)*a ≤ j*p*b)
    (small : b ≤ ((j-1:ℕ):ℝ)*p^(j-1-1)) :
    a ≤ j*p^(j-1) := by
  have k : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] at small
  have eq : p^(j-1) = p^(j-1-1)*p := by
    rw [← pow_succ, show j-1-1+1 = j-1 by omega]
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)-1 by linarith)
  have s := mul_le_mul_of_nonneg_left small (show 0 ≤ j*p from
    mul_nonneg (Nat.cast_nonneg _) (by linarith))
  linarith

theorem mass_rank (t : Tight S n) (f : Coupling S L m) (np : 0 < n)
    (pp : 1 ≤ p) (rate : n ≤ m*p) (dist : Distinct S)
    (j : ℕ) (sub : C₀ ⊆ S) (dim : d (sp C₀) ≤ j) :
    size C₀ ≤ (j:ℝ)*p^(j-1) := by
  induction j using Nat.strong_induction_on generalizing C₀ with
  | ind j ih =>
    have pos := zero_lt_one.trans_le pp
    by_cases non : C₀.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp non,size,card_empty,Nat.cast_zero]
      positivity
    by_cases big : 1 < C₀.card
    case neg =>
      obtain ⟨x,hx⟩ := non
      have g := (point_rank t sub hx).trans dim
      have low : (1:ℝ) ≤ j := by exact_mod_cast g
      have ex : size C₀ ≤ 1 := by exact_mod_cast le_of_not_gt big
      exact ex.trans (one_le_mul_of_one_le_of_one_le low (one_le_pow₀ pp))
    have r2 := dim_two t sub dist big
    obtain ⟨z,⟨x,hx,hz⟩,g⟩ := balanced_cut t f np pp rate sub r2
    let B := C₀.filter fun y => z y = 0
    have bc : B ⊆ C₀ := filter_subset _ _
    have lt : sp B < sp C₀ := by
      refine lt_of_le_not_ge (sp_mono bc) fun le => hz ?_
      have e : sp B ≤ z.ker :=
        span_le.mpr (fun _ h => LinearMap.mem_ker.mpr (mem_filter.mp h).2)
      exact LinearMap.mem_ker.mp (e (le (mem_sp hx)))
    have sr : d (sp B) < d (sp C₀) := Submodule.finrank_lt_finrank_of_lt lt
    have small := ih (d (sp C₀)-1) (by omega) (bc.trans sub) (by omega)
    exact (mass_step r2 pp g small).trans (mul_le_mul (Nat.cast_le.mpr dim)
      (pow_le_pow_right₀ pp (Nat.sub_le_sub_right dim 1)) (by positivity) (by positivity))

theorem full_mass (t : Tight S n) (f : Coupling S L m) (np : 0 < n)
    (pp : 1 ≤ p) (rate : n ≤ m*p) (dist : Distinct S) : Mass p S :=
  fun W => mass_rank t f np pp rate dist (d W) (filter_subset _ _)
    (Submodule.finrank_mono (sp_inside S W))

end Incidence.Arrays
