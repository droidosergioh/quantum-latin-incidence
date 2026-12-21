module

public import Incidence.Info

/-! # Exact two-partition inequality
The joint cells are counted once. The proof uses the log tangent
inequality, so zero-mass classes need no special convention. -/

@[expose] public section
noncomputable section
namespace Incidence.Info
open Finset
open scoped Classical

variable {X Y Z W : Type*} {A B : Finset X} {f : X → Y} {g : X → Z}
    {h : X → W} {x y : X}

theorem one_per_value (A : Finset X) (f : X → Y) (w : Y → ℝ) :
    ∑ x ∈ A, w (f x) / mult A f x = ∑ t ∈ A.image f, w t := by
  rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ A, f x ∈ A.image f from
    fun _ hx => mem_image_of_mem f hx)]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  change ∑ y ∈ part A f z, w (f y) / mult A f y = w (f z)
  have eq : ∑ y ∈ part A f z, w (f y) / mult A f y =
      ∑ _y ∈ part A f z, w (f z) / mult A f z := by
    refine sum_congr rfl fun y hy => ?_
    have he := (mem_filter.mp hy).2
    rw [he,mult_eq A he]
  rw [eq,sum_const,nsmul_eq_mul]
  change mult A f z * _ = _
  exact mul_div_cancel₀ _ (mult_pos f hz).ne'

theorem size_image_bound (A B : Finset X) (f : X → Y) :
    ∑ x ∈ A, mult B f x / mult A f x ≤ size B := by
  have t := one_per_value A f (fun y => size (B.filter fun x => f x = y))
  change ∑ x ∈ A, mult B f x / mult A f x = _ at t
  rw [t]
  unfold size
  exact_mod_cast (sum_card_fiberwise_eq_card_filter B (A.image f) f).le.trans
    (card_filter_le _ _)

theorem weighted_parts (A : Finset X) (f : X → Y) (w : X → ℝ) :
    (∑ x ∈ A, mult A f x * w x) = ∑ x ∈ A, ∑ y ∈ part A f x, w y := by
  simp only [part,sum_filter]
  rw [sum_comm (s := A) (t := A)]
  apply sum_congr rfl
  intro x _
  have hx : ∑ y ∈ A, (if f x = f y then w x else 0) =
      ∑ _y ∈ part A f x, w x := by
    rw [part,sum_filter]
    exact sum_congr rfl fun y _ => by rw [eq_comm (a := f x)]
  rw [hx,sum_const,nsmul_eq_mul]
  rfl

theorem part_mult (hx : f y = f x) :
    mult (part A f x) g y = mult A (fun z => (f z,g z)) y := by
  simp [mult,part,filter_filter,hx]

theorem part_full (hy : y ∈ A)
    (coarse : ∀ y ∈ A, ∀ z ∈ A, g z = g y → h z = h y)
    (hx : h y = h x) : mult (part A h x) g y = mult A g y := by
  unfold mult
  congr 1
  ext z
  simp only [part,mem_filter]
  exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,(coarse y hy z a b).trans hx⟩,b⟩⟩

theorem joint_budget
    (a : ∀ x ∈ A, ∀ y ∈ A, f y = f x → h y = h x)
    (b : ∀ x ∈ A, ∀ y ∈ A, g y = g x → h y = h x) :
    (∑ x ∈ A, mult A f x * (mult A g x /
      mult A (fun y => (f y,g y)) x / mult A h x)) ≤ size A := by
  rw [weighted_parts]
  have target : size A = ∑ _x ∈ A, (1:ℝ) := by simp [size]
  rw [target]
  refine sum_le_sum fun x hx => ?_
  have pos := mult_pos h hx
  have cmp := size_image_bound (part A f x) (part A h x) g
  have hsum : (∑ y ∈ part A f x, mult A g y / mult A (fun z => (f z,g z)) y /
      mult A h y) =
      (∑ y ∈ part A f x, mult (part A h x) g y / mult (part A f x) g y) / mult A h x := by
    rw [sum_div]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨inA,eq⟩ := mem_filter.mp hy
    have same := a x hx y inA eq
    rw [part_full inA b same,part_mult eq,mult_eq A same]
  rw [hsum,div_le_iff₀ pos,one_mul]
  exact cmp

theorem joint_raw
    (a : ∀ x ∈ A, ∀ y ∈ A, f y = f x → h y = h x)
    (b : ∀ x ∈ A, ∀ y ∈ A, g y = g x → h y = h x) :
    raw A h + raw A (fun y => (f y,g y)) ≤ raw A f + raw A g := by
  let j := fun y => (f y,g y)
  let r := fun x => mult A f x * (mult A g x / mult A j x / mult A h x)
  have pos : ∀ x ∈ A, 0 < r x := fun x hx => mul_pos (mult_pos f hx)
    (div_pos (div_pos (mult_pos g hx) (mult_pos j hx)) (mult_pos h hx))
  have est := log_budget pos (joint_budget a b)
  have eq : ∑ x ∈ A, Real.log (r x) =
      raw A h - raw A f + (raw A j - raw A g) := by
    rw [raw_diff,raw_diff,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have u := mult_pos f hx
    have v := mult_pos g hx
    have s := mult_pos h hx
    have t := mult_pos j hx
    rw [show r x = mult A f x * (mult A g x / mult A j x / mult A h x) by rfl,
      Real.log_mul u.ne' (by positivity), Real.log_div (by positivity) s.ne',
      Real.log_div v.ne' t.ne']
    ring
  change raw A h + raw A j ≤ _
  linarith

end Incidence.Info
