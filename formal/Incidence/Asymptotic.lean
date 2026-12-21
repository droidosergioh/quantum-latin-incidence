module

public import Incidence.Hermitian

/-! # The geometric limit
The space and sets can depend on the index, and the parameter
need not take integer values. It suffices to assume inverse-cubic
sparsity for every fixed positive codimension fraction. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module Filter
open scoped Classical InnerProductSpace Topology
universe u

variable {ι : Type*} {L : Filter ι} {p : ι → ℝ} {γ δ : ℝ}

/-- The scaled density of ordered orthogonal pairs tends to zero. -/
theorem geometric_limit (hd : 0 < δ) (hg : 8*δ < γ)
    {V : ι → Type u} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (X B : ∀ i, Finset (V i)) (hp : Tendsto p L atTop)
    (left : Tendsto (fun i => logp (p i) (size (X i)) / p i) L (𝓝 γ))
    (right : Tendsto (fun i => logp (p i) (size (B i)) / p i) L (𝓝 γ))
    (thin : ∀ η : ℝ, 0 < η → ∀ᶠ i in L, SparseSpan (p i) η (X i))
    (ok : ∀ᶠ i in L, (X i).Nonempty ∧ (B i).Nonempty ∧ Mass (p i) (X i) ∧
      Mass (p i) (B i) ∧ Hyperplanes (p i) (X i) ∧
      r (sp (X i)) + r (sp (B i) ⊓ (sp (X i))ᗮ) ≤ (γ+δ)*p i) :
    Tendsto (fun i => p i * perpendicular (X i) (B i) / (size (X i) * size (B i))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro c hc
  obtain ⟨η,s,ev⟩ := orthogonal_incidence.{u} hd hg hc
  have t : γ-η < γ := sub_lt_self γ s
  have b : γ < γ+η := lt_add_of_pos_right γ s
  filter_upwards [hp.eventually ev, hp.eventually (eventually_gt_atTop 0),
    left.eventually_const_lt t, left.eventually_lt_const b,
    right.eventually_const_lt t, thin η s, ok] with i h pos low high many sparse o
  obtain ⟨x,y,xm,ym,cut,dim⟩ := o
  have g := h _ _ x y xm ym cut sparse ((lt_div_iff₀ pos).mp low).le
    ((div_lt_iff₀ pos).mp high).le ((lt_div_iff₀ pos).mp many).le dim
  have a := mul_pos (size_pos x) (size_pos y)
  have f : 0 ≤ perpendicular (X i) (B i) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (mul_nonneg pos.le f) a.le),div_lt_iff₀ a]
  have e : p i * (c/p i * size (X i) * size (B i)) = c*(size (X i)*size (B i)) := by
    field_simp
  exact (mul_lt_mul_of_pos_left g pos).trans_eq e

end Incidence
