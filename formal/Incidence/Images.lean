module

public import Incidence.Blocks

/-! # Evaluation of a projected span of rank-one operators -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Module Submodule Finset Balance
open scoped Classical InnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] {v : ι → E} {U T S B : Finset ι}
    {A : Finset E} {a : E} {i : ι} {k : ℕ} {n h b : ℝ}

def cells (v : ι → E) (U : Finset ι) (a : E) := U.filter fun i => ⟪v i,a⟫_ℂ ≠ 0

def supp (v : ι → E) (A : Finset E) (i : ι) := A.filter fun a => ⟪v i,a⟫_ℂ ≠ 0

def matrices (v : ι → E) := proj ∘ v

def compressed (Q : E →ₗ[ℂ] F) (v : ι → E) : ι → E →ₗ[ℂ] F :=
  (Q.compRight ℂ) ∘ matrices v

theorem compressed_apply (Q : E →ₗ[ℂ] F) (v : ι → E) (i : ι) (a : E) :
    compressed Q v i a = ⟪v i,a⟫_ℂ • (Q (v i)) := by
  change Q (⟪v i,a⟫_ℂ • v i) = _
  rw [map_smul]

theorem eval_block (Q : E →ₗ[ℂ] F) (v : ι → E) (U : Finset ι) (a : E) :
    (block (compressed Q v) U).map (LinearMap.applyₗ a) =
      block (Q ∘ v) (cells v U a) := by
  rw [← block_map]
  apply le_antisymm
  · apply block_le
    intro i hi
    change compressed Q v i a ∈ _
    rw [compressed_apply]
    by_cases h : ⟪v i,a⟫_ℂ = 0
    · simp [h]
    exact Submodule.smul_mem _ _ (mem_block (Q ∘ v) (mem_filter.mpr ⟨hi,h⟩))
  · apply block_le
    intro i hi
    obtain ⟨g,n⟩ := mem_filter.mp hi
    apply (Submodule.smul_mem_iff _ n).mp
    change ⟪v i,a⟫_ℂ • (Q (v i)) ∈ _
    rw [←compressed_apply]
    exact mem_block ((LinearMap.applyₗ a) ∘ compressed Q v) g

theorem original_block (v : ι → E) (U : Finset ι) (a : E) :
    (block (matrices v) U).map (LinearMap.applyₗ a) = block v (cells v U a) := by
  have g : compressed LinearMap.id v = matrices v := by
    ext
    rfl
  have t := eval_block (LinearMap.id (M:=E) (R:=ℂ)) v U a
  rw [g] at t
  exact t

theorem used (ha : a ∈ A) :
    a ∈ U.biUnion (supp v A) ↔ (cells v U a).Nonempty := by
  rw [mem_biUnion,cells,filter_nonempty_iff]
  simp [supp,ha]

theorem uses (v : ι → E) (A : Finset E) (U : Finset ι) :
    ∑ a ∈ A, size (cells v U a) = ∑ i ∈ U, size (supp v A i) := by
  simp_rw [cells,supp,size_filter]
  exact sum_comm

theorem total_uses (sub : B ⊆ U)
    (cap : ∀ i ∈ U, (supp v A i).card ≤ k) :
    ∑ a ∈ A, size (cells v B a) ≤ k * size B := by
  rw [uses]
  have g : ∀ i ∈ B, size (supp v A i) ≤ k := by
    intro i hi
    exact Nat.cast_le.mpr (cap i (sub hi))
  simpa [size,mul_comm] using sum_le_card_nsmul B _ _ g

variable [FiniteDimensional ℂ E]

theorem evaluated_rank (v : ι → E) (U : Finset ι) (A : Finset E)
    (cap : ∀ i ∈ U, (supp v A i).card ≤ k) :
    ∑ a ∈ A, (rankOf v (cells v U a):ℝ) ≤ k * (rankOf (matrices v) U:ℝ) := by
  obtain ⟨B,sub,card,eq⟩ := basis_block (matrices v) U
  have m : ∀ a ∈ A, (rankOf v (cells v U a):ℝ) ≤ size (cells v B a) := by
    intro a _
    have g : block v (cells v U a) = block v (cells v B a) := by
      rw [←original_block,←original_block,eq]
    change (d (block v (cells v U a)):ℝ) ≤ _
    rw [g]
    exact Nat.cast_le.mpr (rank_le_card _ _)
  refine (sum_le_sum m).trans ?_
  rw [←card]
  exact total_uses sub cap

theorem rank_removed [FiniteDimensional ℂ F] (Q : E →ₗ[ℂ] F)
    (v : ι → E) (U : Finset ι) (a : E) :
    rankOf (compressed Q v) (U \ cells v U a) + rankOf (Q ∘ v) (cells v U a) ≤
      rankOf (compressed Q v) U := by
  have kill : ∀ i ∈ U \ cells v U a, compressed Q v i a = 0 := by
    intro i hi
    rw [compressed_apply]
    by_cases n : ⟪v i,a⟫_ℂ = 0
    · simp [n]
    exact False.elim ((mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,n⟩))
  have g := rank_drop (v:=compressed Q v) (LinearMap.applyₗ a)
    (show U \ cells v U a ⊆ U from sdiff_subset) kill
  have r : rankOf ((LinearMap.applyₗ a) ∘ compressed Q v) U =
      rankOf (Q ∘ v) (cells v U a) := by
    change d (block _ _) = d (block _ _)
    rw [block_map,eval_block]
  rw [r,Nat.add_comm] at g
  exact g

end Incidence.Support
