module

public import Incidence.Coupled

/-! # A genuine hyperplane from the coupling
Only directions with strictly positive projection energy enter the averaging. -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Filter Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}
variable {L : E → E → ℝ} {m : ℝ} {C₀ : Finset E}

theorem point_weight (t : Tight S n) (f : Coupling S L m) (W : Space E) (hx : x ∈ S) :
    m*(r W-1) ≤ ∑ y ∈ S, (if ⟪y,x⟫_ℂ = 0 then weight W y else 0) := by
  have g : ∀ y ∈ S, L x y * weight W y ≤
      (if x = y then m else 0) + (if ⟪y,x⟫_ℂ = 0 then weight W y else 0) := by
    intro y hy
    by_cases e : x = y
    · subst y
      rw [ite_eq_left rfl,f.diag _ hx]
      refine (mul_le_of_le_one_right f.positive.le (weight_unit _ (t.unit x hx))).trans
        (le_add_of_nonneg_right ?_)
      split
      · exact weight_nonneg _ _
      exact le_rfl
    rw [ite_eq_right e,zero_add]
    split
    · exact mul_le_of_le_one_left (weight_nonneg _ _) (f.off _ hx _ hy e)
    next h => rw [f.support _ hx _ hy e h,zero_mul]
  have z := sum_le_sum g
  rw [sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hx,f.energy _ hx] at z
  linarith

theorem weighted_total (t : Tight S n) (f : Coupling S L m) (W : Space E) (sub : C₀ ⊆ S) :
    m*(r W-1)*size C₀ ≤ ∑ y ∈ S, weight W y * size (C₀.filter fun x => ⟪y,x⟫_ℂ = 0) := by
  have g := sum_le_sum (s:=C₀) fun x hx => point_weight t f W (sub hx)
  rw [sum_const,nsmul_eq_mul,sum_comm] at g
  rw [mul_comm _ (size C₀)]
  simp_rw [size_filter,mul_sum, mul_ite, mul_one,mul_zero]
  exact g

theorem weighted_pick (t : Tight S n) (f : Coupling S L m) (np : 0 < n)
    (pp : 1 ≤ p) (rate : n ≤ m*p) (sub : C₀ ⊆ S) (rank : 2 ≤ r W) :
    ∃ y ∈ S, 0 < weight W y ∧
      (r W-1)*size C₀ ≤ r W*p*size (C₀.filter fun x => ⟪y,x⟫_ℂ = 0) := by
  let T := S.filter fun y => 0 < weight W y
  let Q := fun y => size (C₀.filter fun x => ⟪y,x⟫_ℂ = 0)
  have wp : 0 < r W := by linarith
  have pos : 0 < p := by linarith
  have h : ∑ y ∈ T, weight W y = n*r W :=
    (sum_filter_of_ne fun y _ ne => lt_of_le_of_ne (weight_nonneg W y) (Ne.symm ne)).trans
      (t.weight_sum W)
  have live : T.Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht,sum_empty] at h
    exact (mul_pos np wp).ne h
  have g : m*(r W-1)*size C₀ ≤ ∑ y ∈ T, weight W y*Q y := by
    have e : (∑ y ∈ T, weight W y*Q y) = ∑ y ∈ S, weight W y*Q y := by
      apply sum_filter_of_ne
      intro y _ ne
      exact lt_of_le_of_ne (weight_nonneg W y) fun eq => ne (by rw [←eq,zero_mul])
    rw [e]
    exact weighted_total t f W sub
  have b : (∑ y ∈ T, weight W y*((r W-1)*size C₀)) ≤
      ∑ y ∈ T, weight W y*(r W*p*Q y) := by
    simp_rw [mul_left_comm (weight W _) (r W*p)]
    rw [←sum_mul,←mul_sum,h]
    have nn : 0 ≤ (r W-1) * size C₀ :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have a1 := mul_le_mul_of_nonneg_right rate (mul_nonneg wp.le nn)
    have a2 := mul_le_mul_of_nonneg_left g (mul_pos wp pos).le
    linarith
  obtain ⟨y,hy,le⟩ := exists_le_of_sum_le live b
  obtain ⟨hs,hn⟩ := mem_filter.mp hy
  exact ⟨y,hs,hn,le_of_mul_le_mul_left le hn⟩

theorem balanced_cut (t : Tight S n) (f : Coupling S L m) (np : 0 < n)
    (pp : 1 ≤ p) (rate : n ≤ m*p) (sub : C₀ ⊆ S) (rank : 2 ≤ d (sp C₀)) :
    ∃ z : E →ₗ[ℂ] ℂ, (∃ x ∈ C₀, z x ≠ 0) ∧
      (r (sp C₀)-1)*size C₀ ≤ r (sp C₀)*p*size (C₀.filter fun x => z x = 0) := by
  obtain ⟨y,_,pos,big⟩ := weighted_pick t f np pp rate sub
    (show 2 ≤ r (sp C₀) by exact_mod_cast rank)
  have h : ∃ x ∈ C₀, ⟪y,x⟫_ℂ ≠ 0 := by
    by_contra! h
    have g : sp C₀ ≤ (ℂ ∙ y)ᗮ := span_le.mpr (fun x hx =>
      mem_orthogonal_singleton_iff_inner_right.mpr (h x hx))
    have mem : y ∈ (sp C₀)ᗮ := (mem_orthogonal' _ _).mpr fun x hx =>
      mem_orthogonal_singleton_iff_inner_right.mp (g hx)
    exact pos.ne' (weight_zero.mpr mem)
  refine ⟨innerₛₗ ℂ y,?_,?_⟩
  · simpa only [innerₛₗ_apply_apply] using h
  exact big

end Incidence.Arrays
