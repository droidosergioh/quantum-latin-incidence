module

public import Incidence.Info

/-! # A weighted basis inequality
For every nonnegative objective and weights bounded on each flat, an
independent set earns at least the weighted objective divided by the
rank coefficient. The argument removes one minimum and extends the
independent set after the recursive step. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical

variable {ι E : Type*} [AddCommGroup E] [Module ℂ E] {v : ι → E}
    {A B : Finset ι} {w f : ι → ℝ} {a : ℝ}

def rankOf (v : ι → E) (A : Finset ι) := finrank ℂ (Submodule.span ℂ (v '' (A : Set ι)))

def spread (A : Finset ι) (v : ι → E) (w : ι → ℝ) (a : ℝ) :=
  ∀ B ⊆ A, ∑ i ∈ B, w i ≤ a * (rankOf v B:ℝ)

theorem enlarge (sub : B ⊆ A) (ind : LinearIndepOn ℂ v (B : Set ι)) :
    ∃ S : Finset ι, B ⊆ S ∧ S ⊆ A ∧ LinearIndepOn ℂ v (S : Set ι) ∧
      rankOf v A = S.card := by
  have sub' : (B : Set ι) ⊆ (A : Set ι) := sub
  have fin := (A.finite_toSet).subset (ind.extend_subset sub')
  let S := fin.toFinset
  have eq : (S : Set ι) = ind.extend sub' := fin.coe_toFinset
  have iS : LinearIndepOn ℂ v (S : Set ι) := eq.symm ▸ ind.linearIndepOn_extend sub'
  refine ⟨S,?_,?_,iS,?_⟩
  · exact show (B : Set ι) ⊆ (S : Set ι) by rw [eq]; exact ind.subset_extend sub'
  · exact show (S : Set ι) ⊆ (A : Set ι) by rw [eq]; exact ind.extend_subset sub'
  · unfold rankOf
    rw [←ind.span_image_extend_eq_span_image sub',←eq,Set.image_eq_range]
    exact (finrank_span_eq_card iS.linearIndependent).trans (Fintype.card_coe S)

theorem pack (ha : 0 ≤ a) (sp : spread A v w a) (pos : ∀ i ∈ A, 0 ≤ f i) :
    ∃ S ⊆ A, LinearIndepOn ℂ v (S : Set ι) ∧
      ∑ i ∈ A, w i * f i ≤ a * ∑ i ∈ S, f i := by
  induction A using Finset.strongInductionOn generalizing f with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with emp|non
    · subst A
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨j,hj,low⟩ := A.exists_min_image f non
    let g := fun i => f i - f j
    have gp : ∀ i ∈ A, 0 ≤ g i := fun i hi => sub_nonneg.mpr (low _ hi)
    have sm : A.erase j ⊂ A := erase_ssubset hj
    have spec : spread (A.erase j) v w a := fun T sub => sp T (sub.trans sm.1)
    obtain ⟨B,hB,ind,cmp⟩ := ih (A.erase j) sm spec (fun i hi => gp i (sm.1 hi))
    obtain ⟨S,bsub,sub,indS,rk⟩ := enlarge (hB.trans sm.1) ind
    refine ⟨S,sub,indS,?_⟩
    have eq : ∑ i ∈ A, w i * g i = ∑ i ∈ A.erase j, w i * g i := by
      simpa only [g,sub_self,mul_zero,add_zero] using
        (sum_erase_add (f := fun i => w i * g i) _ hj).symm
    have cmp' : ∑ i ∈ A, w i * g i ≤ a * ∑ i ∈ S, g i :=
      eq.le.trans (cmp.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg bsub (fun i hi _ => gp i (sub hi))) ha))
    have top := sp A Subset.rfl
    rw [rk] at top
    have z := mul_le_mul_of_nonneg_right top (pos j hj)
    simp only [g,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul] at cmp'
    linarith

end Incidence.Balance
