module

public import Incidence.Closure

/-! # Counting common hyperplanes

The argument is a double count by induction on the dimension. It uses
an arbitrary family of kernels. Each one may have higher codimension.
-/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule Finset
open scoped Classical
variable {E Y Z : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- A real-valued cardinality for the inequalities with arbitrary weights. -/
abbrev size (A : Finset Z) : ℝ := A.card

theorem size_mono {A B : Finset Z} (h : A ⊆ B) : size A ≤ size B :=
  Nat.cast_le.mpr (card_le_card h)

theorem size_pos {A : Finset Z} (h : A.Nonempty) : 0 < size A :=
  Nat.cast_pos.mpr (card_pos.mpr h)

theorem size_filter (A : Finset Z) (p : Z → Prop) [DecidablePred p] :
    size (A.filter p) = ∑ z ∈ A, if p z then (1:ℝ) else 0 := by
  exact (sum_boole p A).symm

theorem average (B : Finset Y) (A : Finset Z) (hB : B.Nonempty)
    (edge : Y → Z → Prop) [∀ y z, Decidable (edge y z)] (b : ℝ)
    (h : ∀ z ∈ A, b * size B ≤ size (B.filter fun y => edge y z)) :
    ∃ y ∈ B, b * size A ≤ size (A.filter fun z => edge y z) := by
  apply exists_le_of_sum_le hB
  have hh := sum_le_sum h
  have eq :
      ∑ z ∈ A, size (B.filter fun y => edge y z) =
      ∑ y ∈ B, size (A.filter fun z => edge y z) := by
    simp_rw [size_filter]
    rw [sum_comm]
  rw [← eq, sum_const, nsmul_eq_mul]
  rw [sum_const, nsmul_eq_mul] at hh
  convert hh using 1
  unfold size
  ring

/-- An eligible direction is a space of dimension k+1 which can be
retained while any containing space of dimension at least k+2 is cut,
on a fraction b of all choices. -/
theorem count_directions (B : Finset Y) (hB : B.Nonempty)
    (K : Y → Space E) (D : Finset (Space E)) (k : ℕ)
    (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : ∀ W ∈ D, d W = k + 1)
    (hp : ∀ W ∈ D, ∀ U, W ≤ U → k + 2 ≤ d U →
      b * size B ≤ size (B.filter fun y => W ≤ K y ∧ ¬ U ≤ K y)) :
    size D ≤ (1/b) ^ (finrank ℂ E - (k+1)) := by
  have h1 : 1 ≤ 1/b := (le_div_iff₀ hb).mpr (by simpa using hb')
  suffices hi : ∀ (t : ℕ) (U : Space E) (A : Finset (Space E)), A ⊆ D →
      (∀ W ∈ A, W ≤ U) → d U ≤ k + 1 + t → size A ≤ (1/b) ^ t by
    refine hi _ ⊤ D (fun _ h => h) (fun _ _ => le_top) ?_
    have ht : d (⊤ : Space E) ≤ finrank ℂ E := Submodule.finrank_le _
    omega
  have hbase (U : Space E) (A : Finset (Space E)) (hA : A ⊆ D)
      (hU : ∀ W ∈ A, W ≤ U) (hu : d U ≤ k+1) : size A ≤ 1 := by
    have he : ∀ W ∈ A, W = U := by
      intro W hW
      exact eq_of_le_of_finrank_le (hU W hW) (hu.trans (hd W (hA hW)).ge)
    have hc : A.card ≤ 1 := card_le_one.mpr fun W hw W' hw' =>
      (he W hw).trans (he W' hw').symm
    exact_mod_cast hc
  intro t
  induction t with
  | zero =>
    intro U A hA hU hu
    rw [pow_zero]
    exact hbase _ _ hA hU hu
  | succ t ih =>
    intro U A hA hU hu
    by_cases hdim : d U ≤ k + 1
    · exact (hbase U A hA hU hdim).trans (one_le_pow₀ h1)
    by_cases he : A = ∅
    · simp [he, size, pow_nonneg hb.le]
    obtain ⟨y,_,hy⟩ := average B A hB (fun y W => W ≤ K y ∧ ¬ U ≤ K y) b
      (fun W hW => hp W (hA hW) U (hU W hW) (by omega))
    let A' := A.filter fun W => W ≤ K y ∧ ¬ U ≤ K y
    have hpos : 0 < size A' := lt_of_lt_of_le
      (mul_pos hb (size_pos (ne_empty_iff_nonempty.mp he))) hy
    obtain ⟨W,hw⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    have hne := (mem_filter.mp hw).2.2
    have hlt : U ⊓ K y < U := lt_of_le_of_ne inf_le_left
      (fun h => hne (h ▸ (inf_le_right : U ⊓ K y ≤ K y)))
    have hd' : d (U ⊓ K y) < d U := finrank_lt_finrank_of_lt hlt
    have ha' : A' ⊆ D := (filter_subset _ A).trans hA
    have hu' : ∀ V ∈ A', V ≤ U ⊓ K y := fun V hv =>
      le_inf (hU V (mem_filter.mp hv).1) (mem_filter.mp hv).2.1
    have hstep := ih _ A' ha' hu' (by omega)
    rw [pow_succ, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact hy.trans hstep)

end Incidence
