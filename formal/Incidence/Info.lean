module

public import Incidence.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Entropy of a finite partition
The input is uniform on a finite set A. We first sum the natural
logarithms without dividing by the size of A or by the log base.
No assumption of full support on an auxiliary alphabet is needed. -/

@[expose] public section
noncomputable section
namespace Incidence.Info
open Finset
open scoped Classical

variable {X Y Z : Type*} {A B : Finset X} {x y : X}

def part (A : Finset X) (f : X → Y) (x : X) := A.filter fun y => f y = f x
def mult (A : Finset X) (f : X → Y) (x : X) := size (part A f x)
def raw (A : Finset X) (f : X → Y) :=
  ∑ x ∈ A, (Real.log (size A) - Real.log (mult A f x))
def H (p : ℝ) (A : Finset X) (f : X → Y) := raw A f / (size A * Real.log p)

theorem one_mult (f : X → Y) (h : x ∈ A) : 1 ≤ mult A f x := by
  have pos : 1 ≤ (part A f x).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩
  unfold mult size
  exact_mod_cast pos

theorem mult_pos (f : X → Y) (h : x ∈ A) : 0 < mult A f x :=
  one_pos.trans_le (one_mult f h)

theorem mult_bound (A : Finset X) (f : X → Y) (x : X) : mult A f x ≤ size A :=
  size_mono (filter_subset _ _)

theorem mult_eq (A : Finset X) {f : X → Y} (e : f x = f y) :
    mult A f x = mult A f y := by simp [mult,part,e]

theorem mult_le {f : X → Y} {g : X → Z}
    (h : ∀ y ∈ A, f y = f x → g y = g x) :
    mult A f x ≤ mult A g x := by
  refine size_mono fun y hy => ?_
  have z := mem_filter.mp hy
  exact mem_filter.mpr ⟨z.1,h y z.1 z.2⟩

theorem mult_subset (sub : A ⊆ B) (f : X → Y) (x : X) :
    mult A f x ≤ mult B f x :=
  size_mono (filter_subset_filter _ sub)

theorem size_log (f : X → Y) (h : x ∈ A) :
    0 ≤ Real.log (size A) - Real.log (mult A f x) :=
  sub_nonneg.mpr (Real.log_le_log (mult_pos f h) (mult_bound A f x))

theorem raw_nonneg (A : Finset X) (f : X → Y) : 0 ≤ raw A f :=
  sum_nonneg fun _ hx => size_log f hx

theorem raw_expand (A : Finset X) (f : X → Y) :
    raw A f = size A * Real.log (size A) - ∑ x ∈ A, Real.log (mult A f x) := by
  rw [raw,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem raw_bound (A : Finset X) (f : X → Y) :
    raw A f ≤ size A * Real.log (size A) := by
  rw [raw_expand]
  exact sub_le_self _ (sum_nonneg fun _ h => Real.log_nonneg (one_mult f h))

theorem raw_decreasing {f : X → Y} {g : X → Z}
    (h : ∀ x ∈ A, ∀ y ∈ A, f y = f x → g y = g x) :
    raw A g ≤ raw A f := by
  exact sum_le_sum fun x hx => sub_le_sub_left (Real.log_le_log (mult_pos f hx)
    (mult_le (h x hx))) _

theorem raw_injective {f : X → Y} (a : Set.InjOn f (↑A : Set X)) :
    raw A f = size A * Real.log (size A) := by
  rw [raw_expand]
  suffices hh : ∑ x ∈ A, Real.log (mult A f x) = 0 by rw [hh,sub_zero]
  refine sum_eq_zero fun x hx => ?_
  have eq : part A f x = {x} := by
    ext y
    rw [part,mem_filter,mem_singleton]
    exact ⟨fun ⟨hy,e⟩ => a hy hx e,by rintro rfl; exact ⟨hx,rfl⟩⟩
  simp [mult,eq,size]

theorem raw_diff (A : Finset X) (f : X → Y) (g : X → Z) :
    raw A f - raw A g = ∑ x ∈ A, (Real.log (mult A g x) - Real.log (mult A f x)) := by
  rw [raw_expand,raw_expand,sum_sub_distrib]
  ring

theorem H_nonneg {p : ℝ} (a : 1 < p) (A : Finset X) (f : X → Y) :
    0 ≤ H p A f :=
  div_nonneg (raw_nonneg A f) (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos a).le)

theorem normalizer {p : ℝ} (a : 1 < p) (s : A.Nonempty) :
    0 < size A * Real.log p := mul_pos (size_pos s) (Real.log_pos a)

theorem H_self {p : ℝ} {f : X → Y}
    (s : A.Nonempty) (inj : Set.InjOn f (↑A : Set X)) :
    H p A f = Real.log (size A) / Real.log p := by
  rw [H,raw_injective inj,mul_div_mul_left _ _ (size_pos s).ne']

theorem H_bounded {p : ℝ} (a : 1 < p) (f : X → Y) (s : A.Nonempty) :
    H p A f ≤ Real.log (size A) / Real.log p := by
  refine (div_le_div_of_nonneg_right (raw_bound A f) (normalizer a s).le).trans_eq ?_
  exact mul_div_mul_left _ _ (size_pos s).ne'

theorem H_decreasing {p : ℝ} (a : 1 < p) {f : X → Y} {g : X → Z}
    (h : ∀ x ∈ A, ∀ y ∈ A, f y = f x → g y = g x) :
    H p A g ≤ H p A f :=
  div_le_div_of_nonneg_right (raw_decreasing h)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos a).le)

theorem log_budget {q : X → ℝ} (pos : ∀ x ∈ A, 0 < q x)
    (b : ∑ x ∈ A, q x ≤ size A) :
    ∑ x ∈ A, Real.log (q x) ≤ 0 := by
  have z := sum_le_sum (s := A) fun x hx => Real.log_le_sub_one_of_pos (pos x hx)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at z
  exact z.trans (sub_nonpos.mpr b)

end Incidence.Info
