module

public import Incidence.Frame
public import Incidence.Tensor
public import Incidence.Supports

/-! # Restriction and evaluation ranks for indexed families -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Module Submodule Finset Balance
open scoped Classical

variable {ι E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {U V S : Finset ι} {v : ι → E} {i : ι}

def block (v : ι → E) (U : Finset ι) : Space E := Submodule.span ℂ (v '' (U : Set ι))

theorem mem_block (v : ι → E) (hi : i ∈ U) : v i ∈ block v U :=
  subset_span (Set.mem_image_of_mem v hi)

theorem block_le {A : Space E} (g : ∀ i ∈ U, v i ∈ A) : block v U ≤ A := by
  refine span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact g i hi

theorem block_mono (v : ι → E) (s : U ⊆ V) : block v U ≤ block v V :=
  block_le fun _ h => mem_block _ (s h)

theorem block_union (v : ι → E) (U V : Finset ι) :
    block v (U ∪ V) = block v U ⊔ block v V := by
  rw [block,Finset.coe_union,Set.image_union,span_union]
  rfl

theorem block_map (f : E →ₗ[ℂ] F) (v : ι → E) (U : Finset ι) :
    block (f ∘ v) U = (block v U).map f := by
  unfold block
  rw [map_span,Set.image_image]
  rfl

theorem rank_empty (v : ι → E) : rankOf v ∅ = 0 := by
  rw [rankOf,Finset.coe_empty,Set.image_empty,span_empty,finrank_bot]

theorem rank_le_card (v : ι → E) (U : Finset ι) : rankOf v U ≤ U.card := by
  unfold rankOf
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card (R:=ℂ) _).trans card_image_le

variable [FiniteDimensional ℂ E]

theorem rank_one (h : i ∈ U) (n : v i ≠ 0) : 1 ≤ rankOf v U := by
  rw [← finrank_span_singleton (K:=ℂ) n]
  exact Submodule.finrank_mono (span_le.mpr (Set.singleton_subset_iff.mpr (mem_block v h)))

theorem basis_block (v : ι → E) (U : Finset ι) :
    ∃ B ⊆ U, B.card = rankOf v U ∧ block v B = block v U := by
  obtain ⟨B,_,sub,ind,card⟩ := enlarge (v:=v) (empty_subset U)
    (by simp)
  refine ⟨B,sub,card.symm,Submodule.eq_of_le_of_finrank_eq (block_mono _ sub) ?_⟩
  change rankOf v B = rankOf v U
  rw [card,rankOf,Set.image_eq_range]
  exact (finrank_span_eq_card ind.linearIndependent).trans (Fintype.card_coe B)

theorem rank_mono (v : ι → E) (s : U ⊆ V) : rankOf v U ≤ rankOf v V :=
  Submodule.finrank_mono (block_mono v s)

theorem rank_map (f : E →ₗ[ℂ] F) (v : ι → E) (U : Finset ι) :
    rankOf (f ∘ v) U ≤ rankOf v U := by
  change d (block (f ∘ v) U) ≤ _
  rw [block_map]
  exact finrank_map_le _ _

theorem rank_drop (f : E →ₗ[ℂ] F) (sub : V ⊆ U)
    (kill : ∀ i ∈ V, f (v i) = 0) :
    rankOf (f ∘ v) U + rankOf v V ≤ rankOf v U := by
  change d (block (f ∘ v) U) + d (block v V) ≤ d (block v U)
  rw [block_map, ←map_dim f (block v U)]
  exact Nat.add_le_add_left (Submodule.finrank_mono (le_inf (block_mono _ sub)
    (block_le fun i h => LinearMap.mem_ker.mpr (kill i h)))) _

theorem rank_quotient (v : ι → E) (U V : Finset ι) :
    rankOf v (V ∪ U) = rankOf v V + rankOf ((block v V).mkQ ∘ v) U := by
  have g := map_dim (block v V).mkQ (block v U)
  rw [ker_mkQ,inf_comm] at g
  have h := finrank_sup_add_finrank_inf_eq (block v V) (block v U)
  change d (block v (V ∪ U)) = d (block v V) + d (block ((block v V).mkQ ∘ v) U)
  rw [block_union,block_map]
  unfold d at *
  omega

end Incidence.Support
