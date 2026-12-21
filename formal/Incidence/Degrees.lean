module

public import Incidence.Dimension

/-! # Counting the nonorthogonal pairs over all squares -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

theorem Family.one (q : Family f) (ne : s ≠ t) (B : Finset (Fin k)) (g : Fin k → ℝ)
    (zero : ∀ i, ⟪f i s,f i t⟫_ℂ = 0 → g i = 0) (cap : ∀ i, g i ≤ 1) :
    ∑ i ∈ B, g i ≤ 1 := by
  by_cases hit : ∃ i ∈ B, ⟪f i s,f i t⟫_ℂ ≠ 0
  · obtain ⟨i,hi,yes⟩ := hit
    rw [sum_eq_single i]
    · exact cap i
    · exact fun j _ diff => zero _ (((q.pairs j i diff).product ne).resolve_right yes)
    simp [hi]
  rw [sum_eq_zero]
  · exact zero_le_one
  exact fun i hi => zero i (Classical.byContradiction fun g => hit ⟨i,hi,g⟩)

def different (i j : Fin n) : ℝ := if i = j then 0 else 1

theorem different_sum (i : Fin n) : ∑ j, different i j = (n:ℝ)-1 := by
  have g : ∀ j, different i j = 1 - (if i = j then (1:ℝ) else 0) := by
    intro j
    unfold different
    split <;> norm_num
  simp_rw [g]
  simp [sum_sub_distrib]

theorem Family.edge_bound (q : Family f) (s t : Cell n) :
    (∑ i, edge (f i s) (f i t)) ≤
      (if s = t then (k:ℝ) else 0) + different s.1 t.1 * different s.2 t.2 := by
  by_cases e : s = t
  · subst t
    have g : ∀ i, edge (f i s) (f i s) ≤ 1 := by intro; unfold edge; split <;> norm_num
    simpa [different] using sum_le_card_nsmul univ _ _ (fun i _ => g i)
  rw [ite_eq_right e,zero_add]
  by_cases r : s.1 = t.1
  · have g : ∀ i, edge (f i s) (f i t) = 0 := by
      intro i
      simp [edge,(q.square i).row_orthogonal e r]
    simp [g,different,r]
  by_cases c : s.2 = t.2
  · have g : ∀ i, edge (f i s) (f i t) = 0 := by
      intro i
      simp [edge,(q.square i).col_orthogonal e c]
    simp [g,different,c]
  rw [different,different,ite_eq_right r,ite_eq_right c,one_mul]
  exact q.one e univ _ (fun i h => by simp [edge,h])
    (fun i => by unfold edge; split <;> norm_num)

theorem Family.cell_count (q : Family f) (s : Cell n) :
    (∑ t, ∑ i, edge (f i s) (f i t)) ≤ (k:ℝ) + ((n:ℝ)-1)^2 := by
  refine (sum_le_sum (s:=univ) (fun t _ => q.edge_bound s t)).trans ?_
  rw [sum_add_distrib,Finset.sum_ite_eq,Fintype.sum_prod_type]
  simp only [← mul_sum,different_sum,←sum_mul]
  simp [sq]

theorem Square.degree_eq (q : Square X) :
    totalDegree (points X) = ∑ s, ∑ t, edge (X s) (X t) := by
  simp_rw [totalDegree,points,sum_image q.injective.injOn]

theorem Family.degree_bound (q : Family f) :
    ∑ i, totalDegree (points (f i)) ≤ (n:ℝ)^2 * ((k:ℝ)+((n:ℝ)-1)^2) := by
  have g : ∀ i, totalDegree (points (f i)) =
      ∑ s, ∑ t, edge (f i s) (f i t) := fun i => (q.square i).degree_eq
  simp_rw [g]
  rw [sum_comm]
  refine le_trans (b:=∑ _s : Cell n, ((k:ℝ)+((n:ℝ)-1)^2)) ?_ ?_
  · refine sum_le_sum fun s _ => ?_
    rw [sum_comm]
    exact q.cell_count s
  simp [Cell,sq,mul_add]

end Incidence.Arrays
