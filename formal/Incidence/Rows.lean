module

public import Incidence.Reducer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Bounds for the number and the energy of entries in a subspace -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Module Submodule Finset Balance
open scoped Classical InnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] {v : ι → E} {U T S B : Finset ι}
    {A : Finset E} {a : E} {i : ι} {k : ℕ} {n h b : ℝ}

def wt (x a : E) := ‖⟪x,a⟫_ℂ‖^2

def massAt (v : ι → E) (U : Finset ι) (a : E) := ∑ i ∈ U, wt (v i) a

structure Bound (v : ι → E) (U : Finset ι) (n : ℝ) : Prop where
  unit : ∀ i ∈ U, ‖v i‖ = 1
  bound : ∀ a : E, ‖a‖ = 1 → massAt v U a ≤ n

structure Reference (A : Finset E) : Prop where
  unit : ∀ a ∈ A, ‖a‖ = 1
  energy : ∀ x : E, ∑ a ∈ A, wt x a = ‖x‖^2
  total : ∀ x : E, ∑ a ∈ A, ⟪a,x⟫_ℂ • a = x

theorem wt_nonneg (x a : E) : 0 ≤ wt x a := sq_nonneg _

theorem wt_one {x a : E} (u : ‖x‖ = 1) (w : ‖a‖ = 1) : wt x a ≤ 1 := by
  have g : ‖⟪x,a⟫_ℂ‖ ≤ 1 := by simpa [u,w] using norm_inner_le_norm (𝕜:=ℂ) x a
  simpa [wt] using pow_le_pow_left₀ (norm_nonneg _) g 2

theorem wt_eq_zero {x a : E} : wt x a = 0 ↔ ⟪x,a⟫_ℂ = 0 := by
  simp [wt]

theorem wt_symm (x a : E) : wt x a = wt a x := by
  unfold wt
  rw [← inner_conj_symm a x,RCLike.norm_conj]

theorem reference {J : Type*} [Fintype J] (e : OrthonormalBasis J ℂ E) :
    Reference (univ.image e) := by
  have g : Set.InjOn e (univ : Finset J) := e.toBasis.injective.injOn
  refine ⟨?_,fun x => ?_,fun x => ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact e.norm_eq_one i
  · rw [sum_image g]
    exact e.sum_sq_norm_inner_left x
  · rw [sum_image g]
    exact e.sum_repr' x

theorem Reference.covers (ref : Reference A) (v : ι → E) (i : ι) :
    v i ∈ sp (supp v A i) := by
  have g : (∑ a ∈ supp v A i, ⟪a,v i⟫_ℂ • a) = v i := by
    refine (sum_filter_of_ne ?_).trans (ref.total _)
    intro a _ ne h
    have e : ⟪a,v i⟫_ℂ = 0 := by rw [←inner_conj_symm,h,map_zero]
    exact ne (by rw [e,zero_smul])
  exact g ▸ (Submodule.sum_mem (sp (supp v A i)) fun a ha =>
    (sp (supp v A i)).smul_mem ⟪a,v i⟫_ℂ (mem_sp ha))

theorem Reference.bound (ref : Reference A) (live : U.Nonempty)
    (cap : ∀ i ∈ U, (supp v A i).card ≤ k)
    (uniform : ∀ x ∈ U, ∀ y ∈ U, supp v A x = supp v A y) :
    rankOf v U ≤ k := by
  obtain ⟨i,hi⟩ := live
  have g : block v U ≤ sp (supp v A i) := by
    refine block_le fun x hx => ?_
    rw [uniform i hi x hx]
    exact ref.covers v x
  have : Module.Finite ℂ (sp (supp v A i)) := FiniteDimensional.span_of_finite _
      (supp v A i).finite_toSet
  exact (Submodule.finrank_mono g).trans
    ((finrank_span_finset_le_card _).trans (cap i hi))

theorem Bound.mono (bb : Bound v S n) (sub : U ⊆ S) : Bound v U n := by
  refine ⟨fun i h => bb.unit i (sub h),fun a ha => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => wt_nonneg _ _)).trans (bb.bound a ha)

theorem massAt_cells (v : ι → E) (S : Finset ι) (a : E) :
    massAt v (cells v S a) a = massAt v S a := by
  apply sum_filter_of_ne
  intro i _ ne
  exact fun h => ne (wt_eq_zero.mpr h)

theorem Bound.cap (bb : Bound v S n) (ha : ‖a‖ = 1) :
    massAt v S a ≤ size (cells v S a) := by
  rw [← massAt_cells]
  have g : ∀ i ∈ cells v S a, wt (v i) a ≤ 1 :=
    fun i hi => wt_one (bb.unit i (mem_filter.mp hi).1) ha
  simpa [massAt,size] using sum_le_card_nsmul (cells v S a) _ _ g

theorem Bound.total (bb : Bound v S n) (ref : Reference A) :
    ∑ a ∈ A, massAt v S a = size S := by
  unfold massAt
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ S, (1:ℝ) := sum_congr rfl fun i hi => by rw [ref.energy,bb.unit i hi,one_pow]
    _ = _ := by simp [size]

variable [FiniteDimensional ℂ E]

theorem Bound.flat (bb : Bound v S n) (W : Space E) :
    size (S.filter fun i => v i ∈ W) ≤ n * r W := by
  let e := stdOrthonormalBasis ℂ W
  let T := S.filter fun i => v i ∈ W
  have tb : Bound v T n := bb.mono (filter_subset _ _)
  have g : ∀ i ∈ T, (∑ j, wt (v i) (e j : E)) = 1 := by
    intro i hi
    let x : W := ⟨v i,(mem_filter.mp hi).2⟩
    change (∑ j, ‖⟪x,e j⟫_ℂ‖^2) = 1
    rw [e.sum_sq_norm_inner_left,← Submodule.norm_coe]
    change ‖v i‖^2 = 1
    rw [tb.unit i hi,one_pow]
  calc
    _ = ∑ _i ∈ T, (1:ℝ) := by simp [size,T]
    _ = ∑ i ∈ T, ∑ j, wt (v i) (e j : E) := (sum_congr rfl g).symm
    _ = ∑ j, massAt v T (e j : E) := sum_comm
    _ ≤ ∑ _j : Fin (finrank ℂ W), n := sum_le_sum fun j _ =>
      tb.bound _ (by rw [Submodule.norm_coe,e.norm_eq_one])
    _ = _ := by simp [r,d,mul_comm]

end Incidence.Support
