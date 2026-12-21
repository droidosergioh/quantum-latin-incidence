module

public import Incidence.Joint

/-! # Entropy of a list with exceptions
The two sets of codewords use separate halves of the total mass.
The factor two contributes only a single flag to the entropy. -/

@[expose] public section
noncomputable section
namespace Incidence.Info
open Finset
open scoped Classical

variable {X Y Z : Type*} {A : Finset X} {f : X → Y} {g : X → Z}
    {B : Finset Y} {M : ℝ}

theorem raw_code (s : A.Nonempty) (f : X → Y) (w : Y → ℝ)
    (pos : ∀ t ∈ A.image f, 0 < w t) (budget : ∑ t ∈ A.image f, w t ≤ 1) :
    raw A f ≤ ∑ x ∈ A, -Real.log (w (f x)) := by
  let q := fun x => size A * w (f x) / mult A f x
  have large := size_pos s
  have h : ∀ x ∈ A, 0 < q x :=
    fun x hx => div_pos (mul_pos large (pos _ (mem_image_of_mem f hx))) (mult_pos f hx)
  have b : ∑ x ∈ A, q x ≤ size A := by
    have e := one_per_value A f (fun y => size A * w y)
    rw [← mul_sum] at e
    exact e.le.trans (mul_le_of_le_one_right large.le budget)
  have z := log_budget h b
  rw [← sub_nonpos,raw,←sum_sub_distrib]
  refine le_trans (sum_le_sum fun x hx => ?_) z
  have o := pos _ (mem_image_of_mem f hx)
  unfold q
  rw [Real.log_div (mul_pos large o).ne' (mult_pos f hx).ne',Real.log_mul large.ne' o.ne']
  linarith

theorem raw_image (s : A.Nonempty) (m : size (A.image f) ≤ M) :
    raw A f ≤ size A * Real.log M := by
  have p := size_pos (s.image f)
  have h := p.trans_le m
  have b : (∑ _y ∈ A.image f, 1/M) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ h,one_mul]
    exact m
  have q := raw_code s f (fun _ => 1/M) (fun _ _ => one_div_pos.mpr h) b
  simpa only [one_div,Real.log_inv,neg_neg,sum_const,nsmul_eq_mul] using q

theorem raw_list (s : A.Nonempty) (f : X → Y) (dim : size B ≤ M) (m : 1 ≤ M) :
    raw A f ≤ size A * Real.log (2*M) +
      size (A.filter fun x => f x ∉ B) * Real.log (size A) := by
  let w := fun y => if y ∈ B then 1/(2*M) else 1/(2*size A)
  have l := size_pos s
  have h := one_pos.trans_le m
  have z : ∀ y ∈ A.image f, 0 < w y := by
    intro y _
    unfold w
    split <;> positivity
  have b : ∑ y ∈ A.image f, w y ≤ 1 := by
    let T := A.image f
    have bound : ∑ y ∈ T, w y ≤
        ∑ y ∈ T, ((if y ∈ B then (1:ℝ) else 0)/(2*M) + 1/(2*size A)) := by
      refine sum_le_sum fun y _ => ?_
      unfold w
      split <;> simp
    rw [sum_add_distrib,←sum_div,←size_filter,sum_const,nsmul_eq_mul] at bound
    have e : size (T.filter fun y => y ∈ B) ≤ M :=
      (size_mono (show (T.filter fun y => y ∈ B) ⊆ B from
        fun _ hy => (mem_filter.mp hy).2)).trans dim
    have h1 : size (T.filter fun y => y ∈ B) / (2*M) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h2 : (T.card:ℝ) * (1/(2*size A)) ≤ 1/2 := by
      have u : (T.card:ℝ) ≤ size A := Nat.cast_le.mpr card_image_le
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    change ∑ y ∈ T, w y ≤ 1
    linarith
  refine (raw_code s f w z b).trans ?_
  have eq : size A * Real.log (2*M) + size (A.filter fun x => f x ∉ B) * Real.log (size A) =
      ∑ x ∈ A, (Real.log (2*M) + (if f x ∉ B then (1:ℝ) else 0) * Real.log (size A)) := by
    rw [sum_add_distrib,←sum_mul,←size_filter,sum_const,nsmul_eq_mul]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  by_cases hit : f x ∈ B
  · simp only [w,hit,↓reduceIte,not_true_eq_false,one_div,Real.log_inv,neg_neg,zero_mul,add_zero,le_refl]
  · simp only [w,hit,not_false_eq_true,↓reduceIte,one_div,Real.log_inv,neg_neg,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) l.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne',one_mul]
    linarith [Real.log_nonneg m]

end Incidence.Info
