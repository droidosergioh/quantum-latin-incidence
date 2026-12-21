module

public import Incidence.Joint

/-! # Charging two binary indicators and a short list
All losses use unnormalised natural logarithms. We allow empty
classes, so that the estimate applies even to a constant flag. -/

@[expose] public section
noncomputable section
namespace Incidence.Info
open Finset
open scoped Classical

variable {X Y Z : Type*} {A B C : Finset X} {f : X → Y} {g : X → Z}

theorem split_part (sub : B ⊆ A) (f : X → Y) (g : X → Z) :
    ∑ x ∈ B, (Real.log (mult A g x) - Real.log (mult A f x)) ≤
      raw B f - raw B g + size B * (Real.log 2 - 1) + size A / 2 := by
  have cmp : ∀ x ∈ B, Real.log (mult A g x) - Real.log (mult A f x) ≤
      (Real.log (mult B g x) - Real.log (mult B f x)) + (Real.log 2 - 1) +
        mult A g x / mult B g x / 2 := by
    intro x hx
    have q := mult_pos g hx
    have r := mult_pos g (sub hx)
    have h := Real.log_le_sub_one_of_pos
      (show 0 < mult A g x / mult B g x / 2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num),Real.log_div r.ne' q.ne'] at h
    linarith [Real.log_le_log (mult_pos f hx) (mult_subset sub f x)]
  have t := sum_le_sum cmp
  rw [sum_add_distrib,sum_add_distrib,←raw_diff,sum_const,nsmul_eq_mul,←sum_div] at t
  exact t.trans (add_le_add_right
    (div_le_div_of_nonneg_right (size_image_bound B A g) (by norm_num)) _)

theorem loss_split (sub : B ⊆ A) (f : X → Y) (g : X → Z) :
    raw A f - raw A g ≤
      (raw B f - raw B g) + (raw (A \ B) f - raw (A \ B) g) + size A * Real.log 2 := by
  have t := add_le_add (split_part (sdiff_subset (s := A) (t := B)) f g) (split_part sub f g)
  rw [sum_sdiff sub,←raw_diff] at t
  have e : size (A \ B) + size B = size A := by
    unfold size
    exact_mod_cast card_sdiff_add_card_eq_card sub
  linarith [congrArg (fun x : ℝ => x * Real.log 2) e]

theorem loss_short (small : ∀ x ∈ A, size ((part A g x).image f) ≤ 3) :
    raw A f - raw A g ≤ size A * Real.log 3 := by
  have bound : ∑ x ∈ A, mult A g x * (1/mult A f x) ≤
      ∑ _x ∈ A, (3:ℝ) := by
    rw [weighted_parts]
    refine sum_le_sum fun x hx => ?_
    have s : part A g x ⊆ A := filter_subset _ _
    calc
      _ ≤ ∑ y ∈ part A g x, (1:ℝ)/mult (part A g x) f y :=
        sum_le_sum fun y hy => one_div_le_one_div_of_le (mult_pos _ hy) (mult_subset s f y)
      _ = size ((part A g x).image f) := by
        rw [one_per_value _ f (fun _ => 1)]
        simp [size]
      _ ≤ _ := small x hx
  rw [sum_const,nsmul_eq_mul] at bound
  simp only [← mul_div_assoc, mul_one] at bound
  have b : ∑ x ∈ A, mult A g x / mult A f x / 3 ≤ size A := by
    rw [← sum_div,div_le_iff₀ (by norm_num)]
    exact bound
  have u := log_budget (fun x hx =>
    div_pos (div_pos (mult_pos g hx) (mult_pos f hx)) (by norm_num : (0:ℝ) < 3)) b
  have eq := sum_congr (s₁ := A) (s₂ := A) rfl fun x hx =>
    show Real.log (mult A g x / mult A f x / 3) =
      (Real.log (mult A g x) - Real.log (mult A f x)) - Real.log 3 by
      rw [Real.log_div (div_pos (mult_pos g hx) (mult_pos f hx)).ne' (by norm_num),
        Real.log_div (mult_pos g hx).ne' (mult_pos f hx).ne']
  rw [eq,sum_sub_distrib,←raw_diff,sum_const,nsmul_eq_mul] at u
  exact sub_nonpos.mp u

theorem two_flags (take : B ⊆ A) (bad : C ⊆ A \ B)
    (short : ∀ x ∈ (A \ B) \ C, size ((part ((A \ B) \ C) g x).image f) ≤ 3) :
    raw A f - raw A g ≤ raw B f - raw B g + size A * Real.log 12 +
      size C * Real.log (size A) := by
  have log12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have lc : raw C f ≤ size C * Real.log (size A) := by
    rcases eq_empty_or_nonempty C with rfl | s
    · simp [raw,size]
    exact (raw_bound C f).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (size_pos s) (size_mono (bad.trans sdiff_subset))) (size_pos s).le)
  have f2 := mul_le_mul_of_nonneg_right (size_mono (show A \ B ⊆ A from sdiff_subset))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have f3 := mul_le_mul_of_nonneg_right (size_mono
    (show (A \ B) \ C ⊆ A from sdiff_subset.trans sdiff_subset))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  rw [log12]
  linarith [loss_short short,loss_split take f g,loss_split bad f g,raw_nonneg C g]

end Incidence.Info
