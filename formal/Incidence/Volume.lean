module

public import Incidence.Packing
public import Mathlib.Topology.Instances.Matrix

/-! # A determinant lower bound for contractions
For any independent subset, the sum of its logarithmic shrinkages is
at most a fixed constant minus the log of the absolute determinant.
Use a completion to a basis and the norm of its determinant form. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical

variable {ι J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : ι → E} {A S : Finset ι} {T : E →ₗ[ℂ] E}

structure Good (T : E →ₗ[ℂ] E) : Prop where
  nonsing : T.det ≠ 0
  contract : ∀ x, ‖T x‖ ≤ ‖x‖

omit [FiniteDimensional ℂ E] in
theorem Good.id : Good (LinearMap.id : E →ₗ[ℂ] E) :=
  ⟨by rw [LinearMap.det_id]; exact one_ne_zero,fun _ => le_rfl⟩

theorem Good.positive (g : Good T) {x : E} (hx : x ≠ 0) : 0 < ‖T x‖ := by
  let L := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr g.nonsing)
  have e : L x ≠ 0 := (map_ne_zero_iff L L.injective).mpr hx
  rw [show T x = L x from (LinearMap.equivOfIsUnitDet_apply _ _).symm]
  exact norm_pos_iff.mpr e

def shrink (T : E →ₗ[ℂ] E) (x : E) := Real.log ‖x‖ - Real.log ‖T x‖

theorem Good.nonnegative (g : Good T) (x : E) : 0 ≤ shrink T x := by
  by_cases e : x = 0
  · simp [shrink,e]
  exact sub_nonneg.mpr (Real.log_le_log (g.positive e) (g.contract x))

theorem basis_det_bound [Fintype J] (b : Basis J ℂ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : E →ₗ[ℂ] E, ‖T.det‖ ≤ c * ∏ j, ‖T (b j)‖ := by
  have cont : Continuous (fun x : J → E => b.det x) := by
    simp only [Basis.det_apply]
    apply Continuous.matrix_det
    refine continuous_matrix fun i j => ?_
    simp only [Basis.toMatrix_apply,← Basis.coord_apply]
    exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  let F : ContinuousMultilinearMap ℂ (fun _ : J => E) ℂ :=
    ⟨b.det.toMultilinearMap,cont⟩
  refine ⟨‖F‖+1,by positivity,fun T => ?_⟩
  have h := F.le_opNorm (T ∘ b)
  change ‖b.det (T ∘ b)‖ ≤ ‖F‖ * ∏ j, ‖T (b j)‖ at h
  rw [b.det_comp,b.det_self,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem basis_shrink [Fintype J] (b : Basis J ℂ E) :
    ∃ M : ℝ, ∀ T : E →ₗ[ℂ] E, Good T →
      (∑ j, shrink T (b j)) + Real.log ‖T.det‖ ≤ M := by
  obtain ⟨c,pos,h⟩ := basis_det_bound b
  refine ⟨(∑ j, Real.log ‖b j‖) + Real.log c,fun T ok => ?_⟩
  have e := Real.log_le_log (norm_pos_iff.mpr ok.nonsing) (h T)
  have non : ∀ j ∈ (univ : Finset J), ‖T (b j)‖ ≠ 0 :=
    fun j _ => (ok.positive (b.ne_zero j)).ne'
  rw [Real.log_mul pos.ne' (prod_ne_zero_iff.mpr non),Real.log_prod non] at e
  simp only [shrink,sum_sub_distrib]
  linarith

theorem independent_shrink (ind : LinearIndepOn ℂ v (S : Set ι)) :
    ∃ M : ℝ, ∀ T : E →ₗ[ℂ] E, Good T →
      (∑ i ∈ S, shrink T (v i)) + Real.log ‖T.det‖ ≤ M := by
  let b := Basis.extend ind.id_image
  let _ := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨M,h⟩ := basis_shrink b
  refine ⟨M,fun T good => le_trans (add_le_add_left ?_ _) (h T good)⟩
  have inc : S.image v ⊆ univ.image b := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have inS : v i ∈ (v '' (S:Set ι)) := ⟨i,hi,rfl⟩
    have inB : v i ∈ Set.range b := by
      rw [show b = Basis.extend ind.id_image by rfl,Basis.range_extend]
      exact Basis.subset_extend ind.id_image inS
    obtain ⟨j,eq⟩ := inB
    exact mem_image.mpr ⟨j,mem_univ _,eq⟩
  have e := sum_le_sum_of_subset_of_nonneg (f := shrink T) inc
    (fun x _ _ => good.nonnegative x)
  rw [sum_image ind.injOn,sum_image b.injective.injOn] at e
  exact e

end Incidence.Balance
