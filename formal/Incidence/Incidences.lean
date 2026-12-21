module

public import Incidence.Calibration

/-! # Uniform asymptotic incidence theorem
The ambient spaces, the sets and the pairing may all vary with p.
For a fixed density target the cardinality slack is uniform. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module Filter
open scoped Classical
universe u v

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {X : Finset E} {B : Finset F} {P : F →ₗ[ℂ] Dual ℂ E}
    {γ δ c ρ η M σ U α A Z β p : ℝ}

def Hyperplanes (p : ℝ) (X : Finset E) :=
  ∀ C ⊆ X, 1 < C.card → ∃ f : E →ₗ[ℂ] ℂ, (∃ x ∈ C, f x ≠ 0) ∧
    size C ≤ 2*p*size (C.filter fun x => f x = 0)

def Thin (p η : ℝ) (X : Finset E) :=
  ∀ S : Space E, r S + (η/2)*p ≤ finrank ℂ E →
    size (inside X S) ≤ 1/p^3*size X

theorem Hyperplanes.round (hp : 1 < p) (h : Hyperplanes p X) (m : Mass p X) :
    Cuts ⌈p⌉₊ X := by
  refine ⟨fun _ sub => m.rounded hp sub,?_⟩
  intro C hc big
  obtain ⟨f,n,e⟩ := h C hc big
  refine ⟨f,n,?_⟩
  have cmp : size C ≤ 2*(⌈p⌉₊:ℝ)*size (C.filter fun x => f x = 0) :=
    e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)) (Nat.cast_nonneg _))
  exact_mod_cast cmp

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem Mass.big_dimension (hp : 1 < p) (h : Mass p X) (non : X.Nonempty)
    (low : (γ-η)*p ≤ logp p (size X)) (budget : 4 ≤ η*p) (sm : (finrank ℂ E:ℝ) ≤ p^2) :
    (γ-2*η)*p ≤ finrank ℂ E := by
  have rank : r (sp X) ≤ finrank ℂ E := Nat.cast_le.mpr (finrank_le _)
  have cmp : logp p (size X) ≤ r (sp X) + 2 :=
      (div_le_iff₀ (Real.log_pos hp)).mpr (h.logupper hp Subset.rfl (rank.trans sm) non)
  linarith

theorem tuned_incidence (h : Tuning γ δ c ρ η M σ U α A Z β)
    (l : Large p c η M σ α A Z β)
    (x : X.Nonempty) (y : B.Nonempty) (left : Mass p X) (right : Mass p B)
    (cuts : Hyperplanes p X) (thin : Thin p η X)
    (low : (γ-η)*p ≤ logp p (size X)) (high : logp p (size X) ≤ (γ+η)*p)
    (many : (γ-η)*p ≤ logp p (size B))
    (dim : (finrank ℂ E:ℝ) + defect P B ≤ (γ+δ)*p) :
    edges P X B < 2*(c/p) * size X * size B := by
  have hp := l.base_lt
  have pp := one_pos.trans hp
  have d0 : (finrank ℂ E:ℝ) ≤ p^2 := by
    have q := mul_le_mul_of_nonneg_right l.ambient pp.le
    have e := mul_le_mul_of_nonneg_right
      (show γ+δ ≤ M by linarith [h.bound,h.slack]) pp.le
    linarith [show 0 ≤ (defect P B:ℝ) from Nat.cast_nonneg _]
  have l0 := left.big_dimension hp x low l.budget d0
  obtain ⟨T,q,m,r⟩ := h.lengths l l0 dim
  have s := h.schedule l r (size_pos x) (size_pos y) low high many
  refine finite_incidence (s.criterion (size_pos x)) x y left right (cuts.round hp left) ?_
  intro S hs
  exact thin S (by linarith [l.budget])

/-- The asserted threshold is independent of the ambient dimensions,
the finite sets and the bilinear pairing. -/
theorem incidence_theorem (hd : 0 < δ) (hg : 8*δ < γ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in atTop,
    ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
      (P : W →ₗ[ℂ] Dual ℂ V) (X : Finset V) (B : Finset W),
    X.Nonempty → B.Nonempty → Mass p X → Mass p B → Hyperplanes p X → Thin p η X →
    (γ-η)*p ≤ logp p (size X) → logp p (size X) ≤ (γ+η)*p →
    (γ-η)*p ≤ logp p (size B) → (finrank ℂ V:ℝ) + defect P B ≤ (γ+δ)*p →
    edges P X B < c/p * size X * size B := by
  obtain ⟨ρ,η,L,s,u,a,A,Z,b,h⟩ := tuning hd hg (show 0 < c/2 by positivity)
  refine ⟨η,h.slack,?_⟩
  filter_upwards [h.eventual] with p l
  intro V W _ _ _ _ _ _ P X B x y left right cuts thin low high many dim
  rw [show c / p = 2*(c/2/p) by ring]
  exact tuned_incidence h l x y left right cuts thin low high many dim

end Incidence
