module

public import Incidence.Mark

/-! # A weighted estimate over lines
Any collection of subsets that uses each distinct pair at most once
and has rank at most three on each subset is allowed. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical InnerProductSpace

variable {ι J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {A I B : Finset ι} {w : ι → ℝ} {a : ℝ} {lines : Finset J}
    {L : J → Finset ι}

theorem off_pairs (A : Finset ι) (v : ι → E) (w : ι → ℝ) :
    off A v w = ∑ z ∈ A.offDiag, offTerm v w z.1 z.2 := by
  rw [off,←sum_product']
  symm
  apply sum_subset (show A.offDiag ⊆ A ×ˢ A from
    fun _ hz => mem_product.mpr ⟨(mem_offDiag.mp hz).1,(mem_offDiag.mp hz).2.1⟩)
  intro z hz no
  have eq : z.1 = z.2 := by
    by_contra ne
    exact no (mem_offDiag.mpr ⟨(mem_product.mp hz).1,(mem_product.mp hz).2,ne⟩)
  exact ite_eq_left eq

theorem sum_off (subset : ∀ l ∈ lines, L l ⊆ A)
    (unique : ∀ l ∈ lines, ∀ k ∈ lines, ∀ i ∈ L l, ∀ j ∈ L l, i ≠ j →
      i ∈ L k → j ∈ L k → l = k)
    (weights : ∀ i ∈ A, 0 ≤ w i) (v : ι → E) :
    (∑ l ∈ lines, off (L l) v w) ≤ off A v w := by
  have sep : (lines : Set J).PairwiseDisjoint (fun l => (L l).offDiag) := by
    intro l hl k hk ne
    refine disjoint_left.mpr fun z u v => ?_
    obtain ⟨i,j,p⟩ := mem_offDiag.mp u
    obtain ⟨r,s,_⟩ := mem_offDiag.mp v
    exact ne (unique l hl k hk _ i _ j p r s)
  have incl : lines.biUnion (fun l => (L l).offDiag) ⊆ A.offDiag := by
    intro z hz
    obtain ⟨l,hl,e⟩ := mem_biUnion.mp hz
    exact offDiag_mono (subset l hl) e
  simp only [off_pairs]
  rw [← sum_biUnion sep]
  refine sum_le_sum_of_subset_of_nonneg incl fun z hz _ => ?_
  obtain ⟨i,j,ne⟩ := mem_offDiag.mp hz
  change 0 ≤ offTerm v w z.1 z.2
  rw [offTerm,ite_eq_right ne]
  exact mul_nonneg (mul_nonneg (weights _ i) (weights _ j)) (sq_nonneg _)

def cross (w : ι → ℝ) (I B A : Finset ι) :=
  (∑ i ∈ A ∩ I, w i) * (∑ j ∈ (A ∩ B) \ mark w (A ∩ B), w j)

theorem cross_le (sub : A ⊆ I ∪ B) (dis : Disjoint I B)
    (order : ∀ i ∈ I, ∀ j ∈ B, w i ≤ w j)
    (on : ∀ i ∈ A, ‖v i‖ = 1) (low : rankOf v A ≤ 3)
    (weights : ∀ i ∈ A, 0 ≤ w i) : cross w I B A ≤ off A v w := by
  have eq : A ∩ I ∪ A ∩ B = A := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have sep : Disjoint (A ∩ I) (A ∩ B) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis)
  refine le_trans ((marking w (A ∩ B)).bound sep
    (fun i hi j hj => order i (mem_inter.mp hi).2 j (mem_inter.mp hj).2)
    (v := v) (by rwa [eq]) (by rwa [eq]) (by rwa [eq])) ?_
  rw [eq]

variable [FiniteDimensional ℂ E]

theorem weighted_lines (ha : 0 ≤ a)
    (sp : spread (I ∪ B) v w a) (nonzero : ∀ i ∈ I ∪ B, v i ≠ 0)
    (weights : ∀ i ∈ I ∪ B, 0 ≤ w i) (tot : ∑ i ∈ I ∪ B, w i = 1)
    (dis : Disjoint I B) (order : ∀ i ∈ I, ∀ j ∈ B, w i ≤ w j)
    (subset : ∀ l ∈ lines, L l ⊆ I ∪ B)
    (unique : ∀ l ∈ lines, ∀ k ∈ lines, ∀ i ∈ L l, ∀ j ∈ L l, i ≠ j →
      i ∈ L k → j ∈ L k → l = k)
    (low : ∀ l ∈ lines, rankOf v (L l) ≤ 3) :
    ∑ l ∈ lines, cross w I B (L l) ≤ a := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨T,ok,h⟩ := scale_energy ha sp weights tot nonzero he
  let u := fun i => unit (T (v i))
  have on : ∀ i ∈ I ∪ B, ‖u i‖ = 1 :=
    fun i hi => unit_norm (norm_pos_iff.mp (ok.positive (nonzero i hi)))
  have cap : off (I ∪ B) u w ≤ energy (I ∪ B) u w := by
    rw [energy_split on w]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ ((sum_off subset unique weights u).trans (cap.trans h))
  refine sum_le_sum fun l hl => cross_le (subset l hl) dis order
    (fun i hi => on _ (subset l hl hi)) ((rank_after v T _).trans (low l hl))
    (fun i hi => weights _ (subset l hl hi))

end Incidence.Balance
