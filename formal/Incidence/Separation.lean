module

public import Incidence.Projectors

/-! # Separation of the traceless evaluation spaces -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

variable [FiniteDimensional ℂ E] {T : Operator E}

theorem Gram_zero (ht : T ∈ space X)
    (test : ∀ s, ∑ t, (wt (X s) (X t):ℂ) * value (X t) T = 0) : T = 0 := by
  have g : ∀ B ∈ space X, (∑ t, conj (value (X t) B) * value (X t) T) = 0 := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B h =>
      obtain ⟨s,_,rfl⟩ := h
      change ∑ t, conj (value (X t) (proj (X s))) * _ = 0
      simp only [value_proj,Complex.conj_ofReal,test]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,add_mul,sum_add_distrib,hx,hy,zero_add]
    | smul a x _ hx =>
      simp only [map_smul,smul_eq_mul,map_mul,mul_assoc,←mul_sum,hx,mul_zero]
  have z : ∑ t, ‖value (X t) T‖^2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (g T ht)
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  have fz := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z
  exact zero_on_points ht fun s => by simpa using fz s (mem_univ _)

theorem Square.rank_min (q : Square X) (r₀ : Fin n) : n ≤ d (space X) := by
  let v : Fin n → space X := fun j => ⟨proj (X (r₀,j)),point_in X _⟩
  have lin : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hx j
    have e := congrArg (fun z : space X => value (X (r₀,j)) ((space X).subtype z)) hx
    rw [map_sum,map_sum,map_zero,map_zero] at e
    simp only [map_smul,smul_eq_mul] at e
    rw [sum_eq_single j] at e
    · change g j * value (X (r₀,j)) (proj (X (r₀,j))) = 0 at e
      rw [value_proj,wt,inner_self_eq_norm_sq_to_K,q.unit] at e
      simpa using e
    · intro i _ ne
      change g i * value (X (r₀,j)) (proj (X (r₀,i))) = 0
      have neq : (r₀,i) ≠ (r₀,j) := fun h => ne (congrArg Prod.snd h)
      rw [value_proj,wt_eq_zero.mpr (q.row_orthogonal neq rfl),Complex.ofReal_zero,mul_zero]
    simp
  simpa using lin.fintype_card_le_finrank

abbrev Components (f : Fin k → Cell n → E) := ∀ i, space (f i)

def word (f : Fin k → Cell n → E) (A : Components f) (s : Cell n) :=
  ∑ i, value (f i s) (A i : Operator E)

def tag (f : Fin k → Cell n → E) (A : Components f) (i : Fin k) :=
  LinearMap.trace ℂ E (A i : Operator E)

theorem Family.separate (q : Family f) (A : Components f)
    (trace_zero : ∀ i, tag f A i = 0) (vanish : ∀ s, word f A s = 0) : A = 0 := by
  funext i
  apply Subtype.ext
  apply Gram_zero (A i).property
  intro s
  have g : ∑ t, (wt (f i s) (f i t):ℂ) * word f A t = 0 := by simp [vanish]
  simp only [word,mul_sum] at g
  rw [sum_comm,sum_eq_single i] at g
  · exact g
  · intro j _ ne
    rw [cross_trace (q.square j) (q.square i) (q.pairs j i ne) (A j).property]
    exact trace_zero j
  simp

end Incidence.Arrays
