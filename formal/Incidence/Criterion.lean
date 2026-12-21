module

public import Incidence.Density

/-! # A finite incidence criterion
The scalar tests are separated from the incidence geometry. They
involve only counts and six choices of lengths and tolerances.
There are no entropy, rank, line or pivot-selection assumptions. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module
open scoped Classical

structure Criterion (D K T q m : ℕ) (p X Y θ G σ b e w : ℝ) : Prop where
  win : Window D T q p σ b e w
  pos : 0 < θ
  ambient : (D:ℝ) + K ≤ p^2
  survive : ((D:ℝ) + K + 2 - w) * Real.log p +
       (D:ℝ) * max (Real.log (1/b) - Real.log p) 0 ≤ Real.log (θ * Y)
  fee : 3*b*Real.log X < θ*(e/2*Real.log p)
  sparse : G ≤ b*X
  low : G*Real.log X ≤ σ/2*(θ*X*Real.log p)
  thin : (D:ℝ)*(G*Real.log X) ≤ e*(θ*X*Real.log p)
  upper : Real.log X / Real.log p + e < 8/9*q + 10/7*((D:ℝ) - T - e)
  lower : (D:ℝ) + e + 2 + σ*((T:ℝ)+q) + (8/9+3/7)*q + 5/3*w ≤ Real.log (θ*X) / Real.log p + T
  cost : ∀ N : ℝ, θ*X ≤ N → N ≤ X → ∃ t h a u : ℝ, b*X ≤ t/2 ∧
    Costs D (D-q) m p N σ t h a u

def Sparse {E : Type*} [AddCommGroup E] [Module ℂ E] (X : Finset E) (e G : ℝ) :=
  ∀ S : Space E, r S ≤ (finrank ℂ E:ℝ)-e+1 → size (inside X S) ≤ G

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {X A : Finset E} {B : Finset F} {P : F →ₗ[ℂ] Dual ℂ E}
    {K T q m : ℕ} {θ p b e w G σ Y : ℝ}

theorem Criterion.sample (h : Criterion (finrank ℂ E) K T q m p (size X) Y θ G σ b e w)
    (non : X.Nonempty) (sm : Sparse X e G) (sub : A ⊆ X) (enough : θ*size X ≤ size A) :
    Sample X A (finrank ℂ E) T q p σ b e w := by
  have pos := size_pos non
  have live := subset_nonempty h.pos non enough
  have log := Real.log_pos h.win.base
  have cmp := Real.log_le_log (size_pos live) (size_mono sub)
  have pay := mul_le_mul_of_nonneg_right enough log.le
  have ep : 0 < e := one_pos.trans_le h.win.tolerance
  have sp := h.win.positive
  refine ⟨live,?_,?_,?_,?_⟩
  · have bp := h.win.keep
    have low := mul_le_mul_of_nonneg_left cmp (show 0 ≤ 3*b*size X by positivity)
    linarith [mul_lt_mul_of_pos_right h.fee pos,
      mul_le_mul_of_nonneg_right enough (show 0 ≤ e/2*Real.log p by positivity)]
  · intro S hs
    have t := (size_mono (inside_mono sub S)).trans (sm S hs)
    have small := mul_le_mul t cmp (log_size_nonneg _) ((Nat.cast_nonneg _).trans t)
    exact ⟨t.trans h.sparse,small.trans (h.low.trans (mul_le_mul_of_nonneg_left pay
      (by positivity))), (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
        (h.thin.trans (mul_le_mul_of_nonneg_left pay ep.le))⟩
  · exact lt_of_le_of_lt (by gcongr) h.upper
  · exact h.lower.trans (add_le_add_left (div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos h.pos pos) enough) log.le) _)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem Criterion.pivots (h : Criterion (finrank ℂ E) K T q m p (size X) Y θ G σ b e w)
    (mass : Mass p X) (cuts : Cuts ⌈p⌉₊ X)
    (sub : A ⊆ X) (enough : θ*size X ≤ size A) : light X A q p σ b := by
  obtain ⟨t,y,a,u,keep,cost⟩ := h.cost (size A) enough (size_mono sub)
  intro R dim
  exact keep.trans (light_pivots h.win.base h.win.ambient (mass.mono sub)
    (cuts.mono sub) (cost.mono h.win.base dim (log_size_nonneg A)))

theorem finite_incidence (h : Criterion (finrank ℂ E) (defect P B) T q m p
    (size X) (size B) θ G σ b e w) (x : X.Nonempty) (y : B.Nonempty)
    (left : Mass p X) (right : Mass p B) (cuts : Cuts ⌈p⌉₊ X) (sm : Sparse X e G) :
    edges P X B < 2*θ * size X * size B := by
  by_contra! high
  let Z := rich P X B θ
  have z : θ * size B ≤ size Z := rich_count x h.pos high
  have zn := subset_nonempty h.pos y z
  have sub : Z ⊆ B := filter_subset _ _
  apply finite_geometry h.win left x Z (kernels P) zn
  · exact fun _ hy => h.sample x sm (filter_subset _ _) (mem_filter.mp hy).2
  · exact fun _ hy => h.pivots left cuts (filter_subset _ _) (mem_filter.mp hy).2
  intro t ht C hc many
  have dsmall : t ≤ finrank ℂ E := by
    have stop := h.win.timing.stop
    omega
  have dim : (finrank ℂ E:ℝ) + defect P Z ≤ (finrank ℂ E:ℝ) + defect P B :=
    add_le_add_right (Nat.cast_le.mpr (Submodule.finrank_mono
      (inf_le_inf_right P.ker (sp_mono sub)))) _
  refine survival h.win.base h.win.keep (right.mono sub) zn (dim.trans h.ambient)
    ?_ dsmall hc many
  have low := h.survive.trans (Real.log_le_log (mul_pos h.pos (size_pos y)) z)
  linarith [mul_le_mul_of_nonneg_right dim (Real.log_pos h.win.base).le]

end Incidence
