module

public import Incidence.Escape
public import Incidence.Rank

/-! # The finite spread assumptions
The mass bound has the original real parameter p. It implies the
hypothesis for the projected rank lemma at the ceiling of p. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset Info
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {R K : Space E} {A X : Finset E} {p : ℝ} {D k : ℕ}

def Mass (p : ℝ) (X : Finset E) :=
  ∀ R : Space E, size (inside X R) ≤ r R * p^(d R - 1)

omit [FiniteDimensional ℂ E] in
theorem inside_mono (sub : A ⊆ X) (R : Space E) : inside A R ⊆ inside X R :=
  filter_subset_filter _ sub

omit [FiniteDimensional ℂ E] in
theorem Mass.mono (h : Mass p X) (sub : A ⊆ X) : Mass p A :=
  fun R => (size_mono (inside_mono sub R)).trans (h R)

omit [FiniteDimensional ℂ E] in
theorem Mass.sp_bound (h : Mass p X) (sub : A ⊆ X) :
    size A ≤ r (sp A) * p^(d (sp A)-1) :=
  (size_mono (show A ⊆ inside X (sp A) from fun _ hx =>
    mem_filter.mpr ⟨sub hx,mem_sp hx⟩)).trans (h _)

omit [FiniteDimensional ℂ E] in
theorem Mass.rounded (h : Mass p X) (hp : 1 < p) (sub : A ⊆ X) :
    A.card ≤ d (sp A) * ⌈p⌉₊^(d (sp A)-1) := by
  have cmp := pow_le_pow_left₀ (one_pos.trans hp).le (Nat.le_ceil p) (d (sp A)-1)
  have r := (h.sp_bound sub).trans
    (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _))
  exact_mod_cast r

theorem ray_rank (R : Space E) (x : E) : d (ray R x) ≤ d R + 1 := by
  by_cases h : x ∈ R
  · rw [(ray_eq _ _).mpr h]
    exact Nat.le_succ _
  · exact (finrank_sup_span_singleton h).le

theorem Mass.count (h : Mass p X) (hp : 1 < p)
    (n : (finrank ℂ E:ℝ) ≤ p^2) (R : Space E) (x : E) :
    mult X (ray R) x ≤ p^(d R+2) := by
  have sub : part X (ray R) x ⊆ inside X (ray R x) := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ray_mem_of_eq (mem_filter.mp hy).2⟩
  have c := (size_mono sub).trans (h (ray R x))
  have dim : r (ray R x) ≤ p^2 := (Nat.cast_le.mpr (finrank_le _)).trans n
  have exp := pow_le_pow_right₀ hp.le (show d (ray R x) - 1 ≤ d R by
    have := ray_rank R x
    omega)
  rw [add_comm,pow_add]
  exact c.trans (mul_le_mul dim exp (pow_nonneg (one_pos.trans hp).le _) (sq_nonneg _))

theorem Mass.fibre (h : Mass p X) (hp : 1 < p)
    (n : (finrank ℂ E:ℝ) ≤ p^2) (s : X.Nonempty) (R : Space E) :
    entropy p X ⊥ - entropy p X R ≤ r R + 2 := by
  refine fibre_via_count hp s fun x hx => ?_
  have q := Real.log_le_log (mult_pos _ hx) (h.count hp n R x)
  rw [Real.log_pow] at q
  push_cast at q
  exact q

theorem Mass.injective (h : Mass p X) : Set.InjOn (ray ⊥) (↑X : Set E) := by
  intro x hx y hy eq
  have cap : size (inside X (ray ⊥ y)) ≤ 1 := by
    have d0 : d (⊥ : Space E) = 0 := finrank_bot ℂ E
    have bound := ray_rank (⊥ : Space E) y
    have atmost : d (ray ⊥ y) ≤ 1 := by omega
    refine (h _).trans ?_
    rw [Nat.sub_eq_zero_of_le atmost,pow_zero,mul_one]
    exact_mod_cast atmost
  have card : (inside X (ray ⊥ y)).card ≤ 1 := by exact_mod_cast cap
  exact card_le_one.mp card x (mem_filter.mpr ⟨hx,ray_mem_of_eq eq⟩)
    y (mem_filter.mpr ⟨hy,mem_ray _ _⟩)

theorem Mass.initial (h : Mass p X) (s : X.Nonempty) :
    entropy p X ⊥ = Real.log (size X) / Real.log p := H_self s h.injective

end Incidence
