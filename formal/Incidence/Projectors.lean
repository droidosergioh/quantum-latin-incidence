module

public import Incidence.Coordinates

/-! # Evaluation on the span of the rank-one projectors -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}

variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

abbrev Operator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E →ₗ[ℂ] E

def space (X : Cell n → E) := block (matrices X) univ
def value (x : E) : Operator E →ₗ[ℂ] ℂ where
  toFun T := ⟪x,T x⟫_ℂ
  map_add' _ _ := by simp [inner_add_right]
  map_smul' _ _ := by simp [inner_smul_right]

theorem value_proj (x y : E) : value x (proj y) = (wt y x : ℂ) := inner_proj _ _

theorem point_in (X : Cell n → E) (s : Cell n) : proj (X s) ∈ space X :=
  mem_block (matrices X) (mem_univ s)

theorem projector_dimension (X : Cell n → E) :
    rankOf proj (points X) = d (space X) := by
  unfold rankOf points space block matrices d
  rw [coe_image,Set.image_image]
  rfl

theorem Square.rows_trace (q : Square X) (T : Operator E) (i : Fin n) :
    ∑ j, value (X (i,j)) T = LinearMap.trace ℂ E T := by
  obtain ⟨e,he⟩ := q.rows i
  simp_rw [he]
  exact (LinearMap.trace_eq_sum_inner T e).symm

theorem Square.cols_trace (q : Square X) (T : Operator E) (j : Fin n) :
    ∑ i, value (X (i,j)) T = LinearMap.trace ℂ E T := by
  obtain ⟨e,he⟩ := q.cols j
  simp_rw [he]
  exact (LinearMap.trace_eq_sum_inner T e).symm

variable [FiniteDimensional ℂ E] {T : Operator E}

omit [FiniteDimensional ℂ E] in
theorem hs_entry {J : Type*} [Fintype J] (e : OrthonormalBasis J ℂ E) (T : Operator E)
    (x : E) : ∑ i, ⟪proj x (e i),T (e i)⟫_ℂ = value x T := by
  have g : ⟪x,T (∑ i, ⟪e i,x⟫_ℂ • e i)⟫_ℂ = value x T := by rw [e.sum_repr']; rfl
  rw [map_sum,inner_sum] at g
  refine Eq.trans (sum_congr rfl fun i _ => ?_) g
  rw [proj,LinearMap.smulRight_apply,innerₛₗ_apply_apply,map_smul,
    inner_smul_left,inner_smul_right,inner_conj_symm]

theorem zero_on_points (U : T ∈ space X)
    (g : ∀ s, value (X s) T = 0) : T = 0 := by
  let e := stdOrthonormalBasis ℂ E
  have h : ∀ B ∈ space X, (∑ i, ⟪B (e i),T (e i)⟫_ℂ) = 0 := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B h =>
      obtain ⟨s,_,rfl⟩ := h
      exact (hs_entry e T (X s)).trans (g s)
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left,sum_add_distrib,hx,hy]
    | smul a x _ hx => simp [inner_smul_left,←mul_sum,hx]
  have z : ∑ i, ‖T (e i)‖^2 = 0 := by
    apply Complex.ofReal_injective
    have r := h T U
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) r
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have f := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z
  apply e.toBasis.ext
  intro i
  have g0 := f i (mem_univ _)
  change T (e i) = 0
  simpa using g0

theorem cross_trace (q : Square X) (q' : Square Y) (o : Orthogonal X Y)
    (ht : T ∈ space X) (s : Cell n) :
    ∑ t, (wt (Y s) (Y t):ℂ) * value (X t) T = LinearMap.trace ℂ E T := by
  induction ht using Submodule.span_induction with
  | mem B h =>
    obtain ⟨i,_,rfl⟩ := h
    change (∑ t, (wt (Y s) (Y t):ℂ) * value (X t) (proj (X i))) = _
    have g := o.mass (X i) (Y s)
    simp_rw [q.unit,q'.unit,one_pow,mul_one] at g
    simp_rw [value_proj]
    rw [show matrices X i = proj (X i) from rfl,proj_trace,q.unit,one_pow,←g,
      Complex.ofReal_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Complex.ofReal_mul,wt_symm (X t),wt_symm (Y t),mul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add,sum_add_distrib,hx,hy]
  | smul a x _ hx =>
    simp only [map_smul,smul_eq_mul,←hx,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end Incidence.Arrays
