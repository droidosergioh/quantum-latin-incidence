module

public import Incidence.Separation

/-! # The sum of projector ranks
Remove the first row and column of a common evaluation array and
retain one additional complex number per square, its trace.
Traceless arrays can be recovered from the interior by row and column sums. -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

abbrev Rest (z : Fin n) := ↥((univ : Finset (Fin n)).erase z)

def record (f : Fin k → Cell n → E) (z : Fin n) :
    Components f →ₗ[ℂ] ((Rest z × Rest z → ℂ) × (Fin k → ℂ)) where
  toFun A := (fun t => word f A (t.1,t.2),tag f A)
  map_add' A B := by ext <;> simp [word,tag,sum_add_distrib]
  map_smul' c A := by ext <;> simp [word,tag,Finset.mul_sum]

theorem recover_line (z : Fin n) {g : Fin n → ℂ} (zero : ∑ i, g i = 0)
    (rest : ∀ i : Fin n, i ≠ z → g i = 0) : ∀ i, g i = 0 := by
  intro i
  by_cases e : i = z
  · subst i
    rw [sum_eq_single z (fun j _ hj => rest j hj) (by simp)] at zero
    exact zero
  exact rest i e

theorem Family.interior (q : Family f) (z : Fin n) {A : Components f} (hz : record f z A = 0) :
    ∀ s, word f A s = 0 := by
  have tags : ∀ i, tag f A i = 0 := fun i =>
    congrFun (show tag f A = 0 from congrArg Prod.snd hz) i
  have rows : ∀ i, (∑ j, word f A (i,j)) = 0 := by
    intro i
    unfold word
    rw [sum_comm]
    exact sum_eq_zero fun j _ => ((q.square j).rows_trace _ i).trans (tags j)
  have cols : ∀ j, (∑ i, word f A (i,j)) = 0 := by
    intro j
    unfold word
    rw [sum_comm]
    exact sum_eq_zero fun i _ => ((q.square i).cols_trace _ j).trans (tags i)
  rintro ⟨i,j⟩
  apply recover_line z (cols j) _ i
  intro i hi
  apply recover_line z (rows i) _ j
  intro j hj
  let c : Rest z × Rest z := (⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩,
    ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩)
  exact congrFun (congrArg Prod.fst hz) c

variable [FiniteDimensional ℂ E]

theorem Family.rank_total (q : Family f) :
    ∑ i, d (space (f i)) ≤ (n-1)^2 + k := by
  let z : Fin n := ⟨0,by have := q.order; omega⟩
  have inj : Function.Injective (record f z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A e
    exact q.separate A (fun i => congrFun (congrArg Prod.snd e) i) (q.interior z e)
  have g := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype,finrank_prod,finrank_pi,finrank_pi,Fintype.card_prod,
    Fintype.card_fin] at g
  have e : Fintype.card (Rest z) = n-1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin]
  rw [e] at g
  rw [sq]
  exact g

theorem Family.size_bound (q : Family f) : k ≤ n-1 := by
  let z : Fin n := ⟨0,by have := q.order; omega⟩
  have g : k*n ≤ (n-1)^2 + k := by
    have h := (sum_le_sum (s:=univ) fun i _ => (q.square i).rank_min z).trans q.rank_total
    simpa using h
  have hn := q.order
  apply le_of_mul_le_mul_right _ (show 0 < n-1 by omega)
  rw [Nat.mul_sub, mul_one,←sq]
  omega

end Incidence.Arrays
