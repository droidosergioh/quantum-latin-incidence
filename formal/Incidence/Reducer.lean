module

public import Incidence.Images

/-! # Choosing a preliminary subspace by a rank difference
Only the finitely many spans of subsets of the marked set are needed.
The quotient map replaces orthogonal projection. -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Module Submodule Finset Balance
open scoped Classical InnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] {v : ι → E} {U T S B : Finset ι}
    {A : Finset E} {a : E} {i : ι} {k : ℕ} {n h b : ℝ}

variable [FiniteDimensional ℂ E]

theorem compressed_quotient (v : ι → E) (U B : Finset ι) :
    rankOf (compressed (block v B).mkQ v) U + rankOf (matrices v) B ≤
      rankOf (matrices v) (B ∪ U) := by
  let Q := (block v B).mkQ
  have kill : ∀ i ∈ B, (Q.compRight ℂ) (matrices v i) = (0 : E →ₗ[ℂ] E ⧸ block v B) := by
    intro i hi
    have e : Q (v i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_block _ hi)
    ext x
    change compressed Q v i x = 0
    rw [compressed_apply,e,smul_zero]
  have sub : B ⊆ B ∪ U := subset_union_left
  have dim := rank_drop (v:=matrices v) _ sub kill
  have sz := rank_mono (compressed Q v) (show U ⊆ B ∪ U from subset_union_right)
  exact (Nat.add_le_add_right sz _).trans dim

theorem reducer (v : ι → E) (S : Finset ι) (h : ℝ) :
    ∃ B ⊆ S, h * (rankOf v B:ℝ) ≤ rankOf (matrices v) S ∧
      ∀ U ⊆ S, (rankOf (compressed (block v B).mkQ v) U:ℝ) ≤
        h * rankOf ((block v B).mkQ ∘ v) U := by
  let f := fun T => (rankOf (matrices v) T:ℝ) - h * rankOf v T
  have live : S.powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨B,hb,best⟩ := exists_max_image S.powerset f live
  have sub := mem_powerset.mp hb
  refine ⟨B,sub,?_,?_⟩
  · have g := best ∅ (mem_powerset.mpr (empty_subset _))
    simp only [f,rank_empty,Nat.cast_zero,mul_zero,sub_zero] at g
    exact (sub_nonneg.mp g).trans (Nat.cast_le.mpr (rank_mono _ sub))
  intro U su
  have g := best (B ∪ U) (mem_powerset.mpr (Finset.union_subset sub su))
  dsimp only [f] at g
  rw [rank_quotient v U B,Nat.cast_add] at g
  have le : (rankOf (compressed (block v B).mkQ v) U:ℝ) + rankOf (matrices v) B ≤
      rankOf (matrices v) (B ∪ U) := by exact_mod_cast compressed_quotient v U B
  linarith

omit [FiniteDimensional ℂ E] in
theorem least_used (cap : ∀ i ∈ U, (supp v A i).card ≤ k)
    (bp : 0 < b) (bad : b < size (U.biUnion (supp v A))) :
    ∃ a ∈ A, (cells v U a).Nonempty ∧ size (cells v U a) ≤ k/b * size U := by
  let Z := U.biUnion (supp v A)
  have non : Z.Nonempty := card_pos.mp (Nat.cast_pos.mp (bp.trans bad))
  have sub : Z ⊆ A := by
    intro a ha
    obtain ⟨_,_,u⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp u).1
  have ex : ∑ a ∈ Z, size (cells v U a) ≤ ∑ _a ∈ Z, k/b * size U := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _))
      ((total_uses Subset.rfl cap).trans ?_)
    rw [sum_const,nsmul_eq_mul,←mul_assoc]
    have g : (k:ℝ) ≤ size Z * (k/b) := by
      rw [← mul_div_assoc,le_div_iff₀ bp,mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right bad.le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right g (Nat.cast_nonneg _)
  obtain ⟨a,ha,low⟩ := exists_le_of_sum_le non ex
  exact ⟨a,sub ha,(used (sub ha)).mp ha,low⟩

theorem peel_of_reducer (sub : T ⊆ S) (outside : ∀ i ∈ T, v i ∉ block v B)
    (rank : ∀ U ⊆ S, (rankOf (compressed (block v B).mkQ v) U:ℝ) ≤
        h * rankOf ((block v B).mkQ ∘ v) U)
    (cap : ∀ i ∈ T, (supp v A i).card ≤ k)
    (bp : 0 < b) (kb : 2*(k:ℝ) ≤ b) :
    Peel T (rankOf ((block v B).mkQ ∘ v)) (rankOf (compressed (block v B).mkQ v))
        (fun U => size (U.biUnion (supp v A)) ≤ b) (k/b) h := by
  refine ⟨by positivity, (div_le_iff₀ bp).mpr (by linarith), ?_,
    fun U su => rank U (su.trans sub), ?_⟩
  · rintro U su ⟨i,hi⟩
    exact rank_one hi fun e => outside i (su hi) ((Submodule.Quotient.mk_eq_zero _).mp e)
  intro U su _ bad
  obtain ⟨a,_,live,cost⟩ := least_used (U:=U) (fun i hi => cap i (su hi)) bp (lt_of_not_ge bad)
  exact ⟨_,filter_subset _ _,live,cost,rank_removed _ _ _ a⟩

end Incidence.Support
