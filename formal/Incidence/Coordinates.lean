module

public import Incidence.Unbounded
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # The hypotheses on an actual family of maximal quantum Latin squares
Rows, columns and cellwise tensor products are literal orthonormal bases.
There is one nonzero entry per ray in each square. -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

structure Square (X : Cell n → E) : Prop where
  rows : ∀ i, ∃ e : OrthonormalBasis (Fin n) ℂ E, ∀ j, X (i,j) = e j
  cols : ∀ j, ∃ e : OrthonormalBasis (Fin n) ℂ E, ∀ i, X (i,j) = e i
  maximal : ∀ s t, X t ∈ ℂ ∙ X s → s = t

def Orthogonal (X Y : Cell n → E) :=
  ∃ e : OrthonormalBasis (Cell n) ℂ (E ⊗[ℂ] E), ∀ s, X s ⊗ₜ[ℂ] Y s = e s

structure Family (f : Fin k → Cell n → E) : Prop where
  order : 2 ≤ n
  many : 1 ≤ k
  square : ∀ i, Square (f i)
  pairs : ∀ i j, i ≠ j → Orthogonal (f i) (f j)

def points (X : Cell n → E) := univ.image X
def parameter (n k : ℕ) : ℝ := ((n:ℝ)-1)/k

variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

theorem Square.unit (q : Square X) (s : Cell n) : ‖X s‖ = 1 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨e,he⟩ := q.rows i
  rw [he,e.norm_eq_one]

theorem Square.injective (q : Square X) : Function.Injective X := by
  intro s t e
  exact q.maximal _ _ (by rw [←e]; exact mem_span_singleton_self _)

theorem Square.row_sum (q : Square X) (i : Fin n) (x : E) :
    ∑ j, proj (X (i,j)) x = x := by
  obtain ⟨e,he⟩ := q.rows i
  simp_rw [he]
  exact e.sum_repr' _

theorem Square.row_mass (q : Square X) (i : Fin n) (x : E) :
    ∑ j, wt (X (i,j)) x = ‖x‖^2 := by
  obtain ⟨e,he⟩ := q.rows i
  simp_rw [he]
  exact e.sum_sq_norm_inner_right _

theorem Square.col_mass (q : Square X) (j : Fin n) (x : E) :
    ∑ i, wt (X (i,j)) x = ‖x‖^2 := by
  obtain ⟨e,he⟩ := q.cols j
  simp_rw [he]
  exact e.sum_sq_norm_inner_right _

theorem Square.row_orthogonal (q : Square X) (ne : s ≠ t) (h : s.1 = t.1) :
    ⟪X s,X t⟫_ℂ = 0 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨l,m⟩ := t
  change i = l at h
  subst l
  obtain ⟨e,he⟩ := q.rows i
  rw [he,he,e.inner_eq_ite,ite_eq_right (by intro eq; subst m; contradiction)]

theorem Square.col_orthogonal (q : Square X) (ne : s ≠ t) (h : s.2 = t.2) :
    ⟪X s,X t⟫_ℂ = 0 := by
  obtain ⟨i,j⟩ := s
  obtain ⟨l,m⟩ := t
  change j = m at h
  subst m
  obtain ⟨e,he⟩ := q.cols j
  rw [he,he,e.inner_eq_ite,ite_eq_right (by intro eq; subst l; contradiction)]

theorem Square.tight (q : Square X) : Tight (points X) n := by
  refine ⟨?_,fun x => ?_⟩
  · intro y hy
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact q.unit s
  rw [points,sum_image q.injective.injOn,Fintype.sum_prod_type]
  simp_rw [q.row_sum]
  simp [Nat.cast_smul_eq_nsmul]

theorem Square.size (q : Square X) : Incidence.size (points X) = (n:ℝ)^2 := by
  rw [points,image_size q.injective]
  simp [Incidence.size,Cell,sq]

theorem Orthogonal.product (h : Orthogonal X Y) (ne : s ≠ t) :
    ⟪X s,X t⟫_ℂ = 0 ∨ ⟪Y s,Y t⟫_ℂ = 0 := by
  obtain ⟨e,he⟩ := h
  rw [←mul_eq_zero,←TensorProduct.inner_tmul,he,he,e.inner_eq_ite,ite_eq_right ne]

theorem Orthogonal.mass (h : Orthogonal X Y) (x y : E) :
    ∑ t, wt (X t) x * wt (Y t) y = ‖x‖^2 * ‖y‖^2 := by
  obtain ⟨e,he⟩ := h
  have g := e.sum_sq_norm_inner_right (x ⊗ₜ[ℂ] y)
  simp_rw [←he,TensorProduct.inner_tmul,TensorProduct.norm_tmul,norm_mul,mul_pow] at g
  exact g

end Incidence.Arrays
