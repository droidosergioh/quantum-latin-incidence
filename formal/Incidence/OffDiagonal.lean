module

public import Incidence.Frame

/-! # Local and global off-diagonal energies
All weights are left unnormalized on the subsets. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {A : Finset ι} {w c : ι → ℝ} {a : ℝ}

theorem energy_of_rank (A : Finset ι) (v : ι → E) (w : ι → ℝ)
    (on : ∀ i ∈ A, ‖v i‖ = 1) (low : rankOf v A ≤ 3) :
    (∑ i ∈ A, w i)^2 / 3 ≤ energy A v w := by
  let V := Submodule.span ℂ (v '' (A : Set ι))
  have fin : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (A.finite_toSet.image v)
  have incl : ∀ i ∈ A, v i ∈ V := fun i hi => subset_span ⟨i,hi,rfl⟩
  let u := fun i => if h : i ∈ A then (⟨v i,incl i h⟩ : V) else 0
  have eq : ∀ i ∈ A, (u i:E) = v i := by
    intro i hi
    simp [u,hi]
  have ok : ∀ i ∈ A, ‖u i‖ = 1 := fun i hi => by
    change ‖(u i:E)‖ = 1
    rw [eq i hi,on i hi]
  refine (frame_lower A u w ok low).trans_eq ?_
  unfold energy
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  change w i * w j * ‖⟪(u i:E),(u j:E)⟫_ℂ‖^2 = _
  rw [eq i hi,eq j hj]

def offTerm (v : ι → E) (w : ι → ℝ) (i j : ι) :=
  if i = j then 0 else w i * w j * ‖⟪v i,v j⟫_ℂ‖^2

def off (A : Finset ι) (v : ι → E) (w : ι → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, offTerm v w i j

theorem off_nonneg (v : ι → E) (weights : ∀ i ∈ A, 0 ≤ w i) :
    0 ≤ off A v w := by
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
  unfold offTerm
  split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (weights _ hi) (weights _ hj)) (sq_nonneg _)

theorem off_mono (v : ι → E) (weights : ∀ i ∈ A, 0 ≤ c i)
    (cap : ∀ i ∈ A, c i ≤ w i) : off A v c ≤ off A v w := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  unfold offTerm
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (cap i hi) (cap j hj) (weights _ hj) ((weights _ hi).trans (cap _ hi)))
      (sq_nonneg _)

theorem energy_split (on : ∀ i ∈ A, ‖v i‖ = 1) (w : ι → ℝ) :
    energy A v w = off A v w + ∑ i ∈ A, (w i)^2 := by
  rw [energy,off,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have eq : (w i)^2 = ∑ j ∈ A, if i = j then w i*w j*‖⟪v i,v j⟫_ℂ‖^2 else 0 := by
    rw [sum_ite_eq_of_mem A i _ hi,inner_self_eq_norm_sq_to_K,on _ hi]
    simp [sq]
  rw [eq,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold offTerm
  split <;> simp

theorem local_lower (on : ∀ i ∈ A, ‖v i‖ = 1) (low : rankOf v A ≤ 3)
    (weights : ∀ i ∈ A, 0 ≤ c i) (cap : ∀ i ∈ A, c i ≤ w i)
    (small : ∀ i ∈ A, c i ≤ a) :
    (∑ i ∈ A, c i)^2 / 3 - a*(∑ i ∈ A, c i) ≤ off A v w := by
  have d : ∑ i ∈ A, (c i)^2 ≤ a * (∑ i ∈ A, c i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (small i hi) (weights i hi)
  have e := energy_of_rank A v c on low
  rw [energy_split on c] at e
  linarith [off_mono v weights cap]

theorem rank_after (v : ι → E) (T : E →ₗ[ℂ] E) (A : Finset ι) :
    rankOf (fun i => unit (T (v i))) A ≤ rankOf v A := by
  let V := Submodule.span ℂ (v '' (A:Set ι))
  have fv : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (A.finite_toSet.image v)
  refine le_trans (finrank_mono (show Submodule.span ℂ
    ((fun i => unit (T (v i))) '' (A : Set ι)) ≤ V.map T from ?_)) (Submodule.finrank_map_le ..)
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact (V.map T).smul_mem _ (mem_map.mpr ⟨v i,subset_span ⟨i,hi,rfl⟩,rfl⟩)

end Incidence.Balance
