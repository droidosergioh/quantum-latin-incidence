module

public import Incidence.Weights

/-! # Transporting the coupling and distinct-ray condition to the finite set of entries -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

def Distinct (S : Finset E) :=
  ∀ x ∈ S, ∀ y ∈ S, y ∈ ℂ ∙ x → x = y

theorem Square.distinct (q : Square X) : Distinct (points X) := by
  intro x hx y hy member
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  exact congrArg X (q.maximal _ _ member)

variable [FiniteDimensional ℂ E]

theorem Family.subspace (q : Family f) (i : Fin k) (s : Cell n) (W : Space E) :
    ∑ t, other f i s t * weight W (f i t) = ((k:ℝ)+1)*r W := by
  simp_rw [weight_axes,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _j : Fin (d W), ((k:ℝ)+1) := by
      refine sum_congr rfl fun j _ => ?_
      simp_rw [wt_symm (axis W j)]
      rw [q.contract,axis_unit,one_pow,mul_one]
    _ = _ := by simp [r,mul_comm,mul_add]

theorem Family.coupled (q : Family f) (i : Fin k) :
    ∃ L, Coupling (points (f i)) L ((k:ℝ)+1) := by
  let z : Fin n := ⟨0,by have := q.order; omega⟩
  let : Nonempty (Cell n) := ⟨(z,z)⟩
  let L : E → E → ℝ := fun x y =>
    other f i (Function.invFun (f i) x) (Function.invFun (f i) y)
  have g : ∀ s t, L (f i s) (f i t) = other f i s t := by
    intro s t
    unfold L
    rw [Function.leftInverse_invFun (q.square i).injective,
      Function.leftInverse_invFun (q.square i).injective]
  refine ⟨L,by positivity,fun _ _ _ _ => other_nn _ _ _ _,fun _ _ _ _ => other_symm _ _ _ _,
    fun _ _ => q.diagonal _ _,?_,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    rw [g]
    exact q.off _ (fun e => ne (congrArg _ e))
  · intro x hx y hy ne hit
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    rw [g]
    exact q.support _ (fun e => ne (congrArg _ e)) hit
  · intro x hx W
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    rw [points,sum_image (q.square i).injective.injOn]
    simp_rw [g]
    exact q.subspace i s W

end Incidence.Arrays
