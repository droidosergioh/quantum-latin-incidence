module

public import Incidence.Partition

/-! # Squared projections and overlaps of subspaces -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def axis (W : Space E) (i : Fin (d W)) : E := stdOrthonormalBasis ℂ W i

theorem axis_mem (W : Space E) (i : Fin (d W)) : axis W i ∈ W :=
  (stdOrthonormalBasis ℂ W i).property

theorem axis_unit (W : Space E) (i : Fin (d W)) : ‖axis W i‖ = 1 :=
  (stdOrthonormalBasis ℂ W).norm_eq_one i

theorem projection_sum (W : Space E) (x : E) :
    (∑ i, proj (axis W i) x) = W.starProjection x := by
  let e := stdOrthonormalBasis ℂ W
  have g : ∀ i, ⟪axis W i,x⟫_ℂ = ⟪e i,W.orthogonalProjectionOnto x⟫_ℂ := by
    intro i
    change ⟪axis W i,x⟫_ℂ = ⟪axis W i,W.starProjection x⟫_ℂ
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (axis_mem W i)]
  have l := congrArg W.subtype (e.sum_repr' (W.orthogonalProjectionOnto x))
  rw [map_sum] at l
  simp_rw [proj,LinearMap.smulRight_apply,innerₛₗ_apply_apply,g]
  simp only [map_smul] at l
  exact l

def weight (W : Space E) (x : E) := ‖W.starProjection x‖^2

theorem weight_nonneg (W : Space E) (x : E) : 0 ≤ weight W x := sq_nonneg _

theorem weight_unit (W : Space E) (u : ‖x‖ = 1) : weight W x ≤ 1 := by
  simpa [u,weight] using pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le x) 2

theorem weight_zero : weight W x = 0 ↔ x ∈ Wᗮ := by
  simp [weight,starProjection_apply_eq_zero_iff]

theorem weight_mono (sub : R ≤ W) (x : E) : weight R x ≤ weight W x := by
  have e : R.starProjection (W.starProjection x) = R.starProjection x := by
    rw [starProjection_apply,orthogonalProjectionOnto_starProjection_of_le sub,
      starProjection_apply]
  have g := R.norm_starProjection_apply_le (W.starProjection x)
  rw [e] at g
  exact pow_le_pow_left₀ (norm_nonneg _) g _

theorem weight_axes (W : Space E) (x : E) :
    weight W x = ∑ i, wt (axis W i) x := by
  let e := stdOrthonormalBasis ℂ W
  have g : ∀ i, ⟪axis W i,x⟫_ℂ = ⟪e i,W.orthogonalProjectionOnto x⟫_ℂ := by
    intro i
    change ⟪axis W i,x⟫_ℂ = ⟪axis W i,W.starProjection x⟫_ℂ
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (axis_mem W i)]
  simp_rw [wt,g]
  exact (e.sum_sq_norm_inner_right _).symm

def overlap (W R : Space E) := ∑ i, weight W (axis R i)

theorem overlap_nonneg (W R : Space E) : 0 ≤ overlap W R :=
  sum_nonneg fun _ _ => weight_nonneg _ _

theorem overlap_symm (W R : Space E) : overlap W R = overlap R W := by
  simp_rw [overlap,weight_axes]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => wt_symm _ _

theorem overlap_mono (sub : R ≤ W) (U : Space E) : overlap R U ≤ overlap W U :=
  sum_le_sum fun _ _ => weight_mono sub _

theorem overlap_compl (W R : Space E) : overlap W R + overlap Wᗮ R = r R := by
  rw [overlap,overlap,←sum_add_distrib]
  calc
    _ = ∑ _i : Fin (d R), (1:ℝ) := sum_congr rfl fun i _ => by
      rw [weight,weight,← norm_sq_eq_add_norm_sq_starProjection,axis_unit,one_pow]
    _ = _ := by simp [r]

theorem overlap_upper (W R : Space E) : overlap W R ≤ r R := by
  linarith [overlap_compl W R,overlap_nonneg Wᗮ R]

theorem overlap_zero (h : R ≤ Wᗮ) : overlap W R = 0 :=
  sum_eq_zero fun i _ => weight_zero.mpr (h (axis_mem R i))

theorem overlap_cost (W R T : Space E) :
    r (T ⊓ Rᗮ) ≤ r T - overlap W T + (r W - overlap W R) := by
  have a : overlap Wᗮ (T ⊓ Rᗮ) ≤ overlap Wᗮ T := by
    rw [overlap_symm,overlap_symm Wᗮ T]
    exact overlap_mono inf_le_left _
  have g : overlap (T ⊓ Rᗮ) W ≤ overlap Rᗮ W := overlap_mono inf_le_right W
  linarith [overlap_compl W T,overlap_compl W (T ⊓ Rᗮ),overlap_compl R W,
    overlap_symm W R,overlap_symm W (T ⊓ Rᗮ)]

end Incidence.Groups
