module

public import Incidence.Submodular

/-! # Entropy cost of independent additional directions
The points counted as pivots need not be sampled from the distribution
whose entropy is measured. This distinction also allows conditioning. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {R S : Space E} {A X : Finset E} {p a b e u : ℝ} {m : ℕ}

def costly (p : ℝ) (A X : Finset E) (R : Space E) (a : ℝ) :=
  X.filter fun x => x ∈ R ∨ a < entropy p A R - entropy p A (ray R x)

theorem projected_cost (hp : 1 < p)
    (small : ∀ S : Space E, R ≤ S → d S ≤ d R + m →
      size (inside X S) ≤ b ∧ errorAt p A S ≤ e)
    (large : b < size (costly p A X R a)) :
    (m:ℝ) * a ≤ entropy p A R + m*e := by
  have build : ∀ k : ℕ, k ≤ m → ∃ S : Space E, R ≤ S ∧ d S = d R + k ∧
      (k:ℝ) * a ≤ entropy p A R - entropy p A S + k*e := by
    intro k hk
    induction k with
    | zero => exact ⟨R,le_rfl,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨W,sub,dim,cost⟩ := ih (by omega)
      have ex : ∃ x ∈ costly p A X R a, x ∉ W := by
        by_contra! h
        have inc : costly p A X R a ⊆ inside X W :=
          fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h x hx⟩
        exact large.not_ge ((size_mono inc).trans (small W sub (by omega)).1)
      obtain ⟨x,hx,hout⟩ := ex
      have drop := (mem_filter.mp hx).2.resolve_left (fun i => hout (sub i))
      have dim' : d (ray W x) = d R + (k+1) := by
        change finrank ℂ (W ⊔ ℂ ∙ x : Space E) = _
        rw [finrank_sup_span_singleton hout]
        exact congrArg Nat.succ dim
      have next : R ≤ ray W x := sub.trans le_sup_left
      have err := (small (ray W x) next (by omega)).2
      have z := projected_chain hp A sub hout (le_refl (ray W x))
      refine ⟨ray W x,next,dim',?_⟩
      push_cast
      linarith
  obtain ⟨S,_,_,bnd⟩ := build m le_rfl
  linarith [entropy_nonneg hp A S]

/-- Supply the chain field of Laws, with one common upper bound e
on the accumulated exceptional contribution. -/
theorem late_cost (hp : 1 < p) (hu : 0 ≤ u)
    (dim : 1 ≤ (finrank ℂ E:ℝ) - r R - e)
    (short : entropy p A R + e < (10/7 + u) * ((finrank ℂ E:ℝ) - r R - e))
    (small : ∀ S : Space E, R ≤ S → r S ≤ (finrank ℂ E:ℝ) - e + 1 →
      size (inside A S) ≤ b ∧ (finrank ℂ E:ℝ) * errorAt p A S ≤ e)
    (he : 1 ≤ e) :
    size (costly p A A R (10/7+u)) ≤ b := by
  let l := (finrank ℂ E:ℝ) - r R - e
  let m := ⌈l⌉₊
  have ceil1 : l ≤ (m:ℝ) := Nat.le_ceil l
  have ceil2 : (m:ℝ) < l+1 := Nat.ceil_lt_add_one (by unfold l; linarith)
  have non : 0 ≤ r R := Nat.cast_nonneg _
  have top : (m:ℝ) ≤ finrank ℂ E := by unfold l at ceil2; linarith
  have hD : 0 < (finrank ℂ E:ℝ) := by linarith
  by_contra! large
  have step : ∀ S : Space E, R ≤ S → d S ≤ d R + m →
      size (inside A S) ≤ b ∧ errorAt p A S ≤ e / finrank ℂ E := by
    intro S sub hs
    have dS : r S ≤ r R + (m:ℝ) := by unfold r; exact_mod_cast hs
    obtain ⟨c,q⟩ := small S sub (by unfold l at ceil2; linarith)
    exact ⟨c,(le_div_iff₀ hD).mpr (by linarith)⟩
  have cmp := projected_cost hp step large
  have ee : (m:ℝ) * (e / finrank ℂ E) ≤ e := by
    have z := mul_le_mul_of_nonneg_right top (show 0 ≤ e / (finrank ℂ E:ℝ) by
      exact div_nonneg (by linarith) hD.le)
    rwa [mul_div_cancel₀ _ hD.ne'] at z
  have ca := mul_le_mul_of_nonneg_left ceil1 (show 0 ≤ (10:ℝ)/7+u by linarith)
  unfold l at ca
  linarith

end Incidence
