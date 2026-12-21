module

public import Incidence.Rays

/-! # Exact projective entropy inequality
The only deviation from submodularity is charged to those x in
the sum R ⊔ S. No auxiliary flag or asymptotic statement is needed. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset Info
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {R S T : Space E} {A : Finset E} {p a : ℝ}

def errorAt (p : ℝ) (A : Finset E) (R : Space E) :=
  size (inside A R) * Real.log (size A) / (size A * Real.log p)

omit [AddCommGroup E] [Module ℂ E] in
theorem log_size_nonneg (A : Finset E) : 0 ≤ Real.log (size A) := by
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h,size]
  · have c : 1 ≤ A.card := card_pos.mpr h
    exact Real.log_nonneg (by exact_mod_cast c)

theorem error_mono (a : 1 < p) (A : Finset E) (sub : R ≤ S) :
    errorAt p A R ≤ errorAt p A S := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (size_mono ?_)
    (log_size_nonneg A)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos a).le)
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩

theorem error_nonneg (a : 1 < p) (A : Finset E) (R : Space E) :
    0 ≤ errorAt p A R :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_size_nonneg A))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos a).le)

theorem recover_raw (A : Finset E) (R S : Space E) :
    raw A (ray (R ⊓ S)) - raw A (fun x => (ray R x,ray S x)) ≤
      size (inside A (R ⊔ S)) * Real.log (size A) := by
  rw [raw_diff,inside,size_filter,sum_mul]
  refine sum_le_sum fun x hx => ?_
  by_cases h : x ∈ R ⊔ S
  · rw [ite_eq_left h,one_mul]
    have b := Real.log_le_log (mult_pos (fun y => (ray R y,ray S y)) hx)
      (mult_bound A _ x)
    exact (sub_le_self _ (Real.log_nonneg (one_mult (ray (R ⊓ S)) hx))).trans b
  · rw [ite_eq_right h,zero_mul,sub_nonpos]
    refine Real.log_le_log (mult_pos _ hx) (mult_le fun y _ e => ?_)
    exact ray_inter h (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem projected_submodular (hp : 1 < p) (A : Finset E) (R S : Space E) :
    entropy p A (R ⊔ S) + entropy p A (R ⊓ S) ≤
      entropy p A R + entropy p A S + errorAt p A (R ⊔ S) := by
  have b := joint_raw (A := A) (f := ray R) (g := ray S) (h := ray (R ⊔ S))
    (fun _ _ _ _ eq => ray_refine le_sup_left eq) (fun _ _ _ _ eq => ray_refine le_sup_right eq)
  unfold entropy H errorAt
  rw [←add_div,←add_div,←add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hp).le)
  linarith [recover_raw A R S]

theorem projected_chain (hp : 1 < p) {R S T : Space E} (A : Finset E) {x : E}
    (sub : R ≤ S) (outside : x ∉ S) (top : ray S x ≤ T) :
    entropy p A R - entropy p A (ray R x) ≤
      entropy p A S - entropy p A (ray S x) + errorAt p A T := by
  have meet : S ⊓ ray R x = R := by
    refine le_antisymm ?_ (le_inf sub le_sup_left)
    intro z hz
    obtain ⟨c,hc⟩ := ray_lift hz.2
    have e : c = 0 := by
      by_contra ne
      apply outside
      apply (S.smul_mem_iff ne).mp
      have g := S.sub_mem hz.1 (sub hc)
      simpa only [sub_sub_cancel] using g
    simpa [e] using hc
  have join : S ⊔ ray R x = ray S x := by rw [ray,←sup_assoc,sup_eq_left.mpr sub]; rfl
  have b := projected_submodular hp A S (ray R x)
  rw [meet,join] at b
  linarith [error_mono hp A top]

theorem fibre_via_count (hp : 1 < p) (hA : A.Nonempty)
    (bounds : ∀ x ∈ A, Real.log (mult A (ray R) x) ≤ a * Real.log p) :
    entropy p A ⊥ - entropy p A R ≤ a := by
  unfold entropy H
  rw [←sub_div,div_le_iff₀ (normalizer hp hA),raw_diff]
  have z : ∑ x ∈ A, (Real.log (mult A (ray R) x) - Real.log (mult A (ray ⊥) x)) ≤
      ∑ _x ∈ A, a*Real.log p := by
    exact sum_le_sum fun _ hx =>
      (sub_le_self _ (Real.log_nonneg (one_mult _ hx))).trans (bounds _ hx)
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans_eq (by unfold size; ring)

end Incidence
