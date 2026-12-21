module

public import Incidence.Squares
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # From large projected rank to small line mass
The finite-dimensional image admits a choice of Hermitian metric.
We transport ranks along an equivalence with a Euclidean space. -/

@[expose] public section
noncomputable section
namespace Incidence.Labels
open Finset Submodule Module Balance
open scoped Classical TensorProduct

variable {E V W ι : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : Finset E} {R : Space E} {I J : Finset (Space E)}
    {m P : ℕ} {a M : ℝ}

theorem transport_rank (e : V ≃ₗ[ℂ] W) (v : ι → V) (S : Finset ι) :
    rankOf (e ∘ v) S = rankOf v S := by
  let L := Submodule.span ℂ (v '' (S : Set ι))
  have h := (equivMapOfInjective e.toLinearMap e.injective L).finrank_eq
  unfold L at h
  rw [map_span,Set.image_image] at h
  exact h.symm

theorem positive_rank [FiniteDimensional ℂ V] {v : ι → V} {S : Finset ι}
    {i : ι} (hi : i ∈ S) (ne : v i ≠ 0) : 1 ≤ rankOf v S := by
  rw [←finrank_span_singleton (K := ℂ) ne]
  refine Submodule.finrank_mono ((span_singleton_le_iff_mem _ _).mpr ?_)
  exact subset_span ⟨i,hi,rfl⟩

variable [FiniteDimensional ℂ E]

theorem rank_threshold (hp : 1 < P) (cuts : Cuts P A)
    {F : Finset (Space E)} (sub : F ⊆ pts A R)
    (many : 2^(finrank ℂ E) * P^(d R + m) ≤ (pre A (ray R) F).card) :
    m*(m+1) ≤ 2*rankOf (quad A R) F := by
  let S := pre A (ray R) F
  have sm : d (sp S ⊓ R.mkQ.ker) ≤ d R := by
    rw [ker_mkQ]
    exact Submodule.finrank_mono inf_le_right
  have goal : 2^d (sp S) * P^(d (sp S ⊓ R.mkQ.ker)+m) ≤ S.card :=
    le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (Submodule.finrank_le (sp S))) (Nat.pow_le_pow_right (by omega)
        (Nat.add_le_add_right sm m))) many
  exact le_trans (projected_rank P hp R.mkQ S (cuts.mono (pre_sub _ _ _)) m goal)
    (Nat.mul_le_mul_left 2 (projected_dim sub))

theorem square_spread (hp : 1 < P) (cuts : Cuts P A) (ha : 0 ≤ a)
    (mass : M = size (pre A (ray R) (pts A R))) (pos : 0 < M)
    (threshold : (2:ℝ)^(finrank ℂ E) * (P:ℝ)^(d R + m) ≤ a * M)
    (triangular : 2 ≤ a * ((m:ℝ)*(m+1))) :
    spread (pts A R) (quad A R) (weight A (ray R) M) a := by
  intro F sub
  rw [total_weight]
  by_cases ne : F.Nonempty
  · have t : size (pre A (ray R) F) ≤ M := by
      rw [mass]
      refine size_mono fun x hx => ?_
      obtain ⟨h,i⟩ := mem_pre.mp hx
      exact mem_pre.mpr ⟨h,sub i⟩
    by_cases large : 2^(finrank ℂ E) * P^(d R+m) ≤ (pre A (ray R) F).card
    · have h : (m:ℝ)*(m+1) ≤ 2*(rankOf (quad A R) F:ℝ) := by
        exact_mod_cast rank_threshold hp cuts sub large
      refine (div_le_one_of_le₀ t pos.le).trans ?_
      linarith [mul_le_mul_of_nonneg_left h ha]
    obtain ⟨i,hi⟩ := ne
    have low : 1 ≤ (rankOf (quad A R) F:ℝ) := by
      exact_mod_cast positive_rank hi (quad_live (sub hi))
    have less : size (pre A (ray R) F) ≤ (2:ℝ)^(finrank ℂ E) * (P:ℝ)^(d R + m) := by
      exact_mod_cast (lt_of_not_ge large).le
    exact ((div_le_iff₀ pos).mpr (less.trans threshold)).trans (le_mul_of_one_le_right ha low)
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp only [pre,notMem_empty,filter_false,size,card_empty,Nat.cast_zero,zero_div]
  exact mul_nonneg ha (Nat.cast_nonneg _)

theorem marked_bound (ha : 0 ≤ a)
    (mass : M = size (pre A (ray R) (pts A R))) (pos : 0 < M)
    (sp : spread (pts A R) (quad A R) (weight A (ray R) M) a)
    (cover : I ∪ J = pts A R) (dis : Disjoint I J)
    (ord : ∀ i ∈ I, ∀ j ∈ J, weight A (ray R) M i ≤ weight A (ray R) M j) :
    ∑ x ∈ pre A (ray R) I, size (miss A R I J (weight A (ray R) M) x) ≤ a*M^2 := by
  let V := (E ⧸ R) ⊗[ℂ] (E ⧸ R)
  let W := EuclideanSpace ℂ (Fin (finrank ℂ V))
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq V W finrank_euclideanSpace_fin.symm
  let v := e ∘ quad A R
  refine missed_pairs cover dis pos (weighted_lines (v := v) ha ?_ ?_ ?_ ?_ dis ord
    ?_ (determined (A := A) (R := R)) ?_)
  · erw [cover]
    intro S sub
    rw [show rankOf v S = _ from transport_rank e (quad A R) S]
    exact sp S sub
  · erw [cover]
    intro i hi
    exact (e.map_eq_zero_iff).not.mpr (quad_live hi)
  · exact fun _ _ => div_nonneg (Nat.cast_nonneg _) pos.le
  · erw [cover,total_weight,←mass,div_self pos.ne']
  · erw [cover]
    exact fun l _ => on_subset _ l
  · intro l hl
    rw [show rankOf v _ = _ from transport_rank e (quad A R) _]
    exact lifted_three hl

end Incidence.Labels
