module

public import Incidence.Tensor

/-! # A finite lower bound on the rank of the projected symmetric squares -/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule Finset
open scoped Classical TensorProduct
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The subspace mass inequality and the availability of hyperplane cuts
are the only geometric assumptions. One may round p up to an integer. -/
structure Cuts (p : ℕ) (S : Finset E) : Prop where
  mass : ∀ T ⊆ S, T.card ≤ d (sp T) * p ^ (d (sp T)-1)
  cut : ∀ T ⊆ S, 1 < T.card → ∃ f : E →ₗ[ℂ] ℂ,
    (∃ x ∈ T, f x ≠ 0) ∧ T.card ≤ 2*p*(T.filter fun x => f x = 0).card

theorem Cuts.mono {p : ℕ} {S T : Finset E} (h : Cuts p S) (ht : T ⊆ S) : Cuts p T :=
  ⟨fun _ hU => h.mass _ (hU.trans ht), fun _ hU => h.cut _ (hU.trans ht)⟩

private theorem large_dim {A D j p m : ℕ} (hp : 1 < p) (hD : 0 < D) (hj : j ≤ D)
    (h : 2^D * p^(m+1) ≤ 2*A) (hu : A ≤ j*p^(j-1)) : m+1 ≤ j := by
  by_contra! hsmall
  have hD' : D ≤ 2^(D-1) := by
    have := Nat.lt_two_pow_self (n := D-1)
    omega
  have heq : 2^D * p^(m+1) = 2 * (2^(D-1) * p^(m+1)) := by
    conv => lhs; lhs; rhs; rw [show D = D-1+1 by omega]
    rw [pow_succ']
    ring
  by_cases hjz : j = 0
  · rw [hjz,zero_mul] at hu
    have hpos : 0 < 2 ^ D * p ^ (m+1) := by positivity
    omega
  have hstrict : j * p^(j-1) < 2^(D-1) * p^(m+1) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (hj.trans hD'))
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) (by positivity)
  omega

private theorem keep_half {A D D' p h h' : ℕ} (hp : 1 < p) (hD : D' < D)
    (hh : h' ≤ h) (hA : 2^D * p^h ≤ 2*A) : 2^D' * p^h' ≤ A := by
  have hh' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show D'+1 ≤ D by omega)) (Nat.pow_le_pow_right (show 0 < p by omega) hh)
  rw [pow_succ', mul_assoc] at hh'
  omega

private theorem keep_cut {A D D' p h h' : ℕ} (hp : 1 < p) (hD : D' < D)
    (hh : h' < h) (hA : 2^D * p^h ≤ 2*p*A) : 2^D' * p^h' ≤ A := by
  have hh' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show D'+1 ≤ D by omega)) (Nat.pow_le_pow_right (show 0 < p by omega)
    (show h'+1 ≤ h by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
  have he : 2*p*(2^D' * p^h') = 2^(D'+1) * p^(h'+1) := by
    rw [pow_succ, pow_succ]
    ring
  rw [he]
  exact hh'.trans hA

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- If the configuration is this large, its projected quadratic tensors have
rank at least the triangular number m(m+1)/2. The projection is arbitrary. -/
theorem projected_rank (p : ℕ) (hp : 1 < p) (Q : E →ₗ[ℂ] F)
    (S : Finset E) (cuts : Cuts p S) (m : ℕ)
    (hbig : 2 ^ d (sp S) * p ^ (d (sp S ⊓ Q.ker) + m) ≤ S.card) :
    m * (m+1) ≤ 2 * d (tensorSpace Q S) := by
  induction S using WellFounded.induction
    (measure (fun T : Finset E => d (sp T))).wf generalizing m with
  | h S ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hlarge : 1 < S.card := by
        apply lt_of_lt_of_le _ hbig
        have h1 : 1 < p^(d (sp S ⊓ Q.ker) + (m+1)) :=
          one_lt_pow₀ hp (by omega)
        have h2 : 1 ≤ 2 ^ d (sp S) := one_le_pow₀ (by decide)
        exact lt_of_lt_of_le h1 (by simpa using (Nat.mul_le_mul_right (p^(d (sp S ⊓ Q.ker) + (m+1))) h2))
      obtain ⟨f,⟨x,hx,hne⟩,hcut⟩ := cuts.cut S (fun _ h => h) hlarge
      let T := S.filter fun z => f z = 0
      let U := S.filter fun z => ¬ f z = 0
      have ht : T ⊆ S := filter_subset _ _
      have hu : U ⊆ S := filter_subset _ _
      have hf : sp T ≤ f.ker := span_le.mpr fun _ h => (mem_filter.mp h).2
      have hlt : d (sp T) < d (sp S) := by
        apply finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne (sp_mono ht)
          (fun he => hne (hf (he.symm ▸ mem_sp hx)))
      have hc : Cuts p T := cuts.mono ht
      have hker : sp T ⊓ Q.ker ≤ sp S ⊓ Q.ker := inf_le_inf_right _ (sp_mono ht)
      have hd : d (sp T ⊓ Q.ker) ≤ d (sp S ⊓ Q.ker) := finrank_mono hker
      have hsmall : d (tensorSpace Q T) ≤ d (tensorSpace Q S) :=
        finrank_mono (tensor_mono Q ht)
      have hcarry :
          2 ^ d (sp T) * p ^ (d (sp T ⊓ Q.ker) + (m+1)) ≤ T.card →
          (m+1) * (m+1+1) ≤ 2 * d (tensorSpace Q S) := by
        intro hsize
        exact (ih T hlt hc (m+1) hsize).trans (Nat.mul_le_mul_left _ hsmall)
      by_cases hhalf : S.card ≤ 2*T.card
      · exact hcarry (keep_half hp hlt (by omega) (hbig.trans hhalf))
      change S.card ≤ 2*p*T.card at hcut
      by_cases hskip : d (sp T ⊓ Q.ker) < d (sp S ⊓ Q.ker)
      · exact hcarry (keep_cut hp hlt (by omega) (hbig.trans hcut))
      have heq : sp T ⊓ Q.ker = sp S ⊓ Q.ker :=
        eq_of_le_of_finrank_le hker (Nat.le_of_not_gt hskip)
      have hk : sp S ⊓ Q.ker ≤ f.ker := heq ▸ (inf_le_left.trans hf)
      have hdrop := tensor_drop Q ht hu f hk
        (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
      have hparts : T.card + U.card = S.card :=
        card_filter_add_card_filter_not (s := S) (fun z => f z = 0)
      have hdU : d (sp U) ≤ d (sp S) := finrank_mono (sp_mono hu)
      have hU : d (sp S ⊓ Q.ker) + m + 1 ≤ d (sp U) := by
        apply large_dim hp (by omega) hdU _ (cuts.mass U hu)
        rw [Nat.add_assoc]
        exact hbig.trans (by omega)
      have hproj := map_dim Q (sp U)
      have hkerU : d (sp U ⊓ Q.ker) ≤ d (sp S ⊓ Q.ker) :=
        finrank_mono (inf_le_inf_right _ (sp_mono hu))
      have hIH := ih T hlt hc m (keep_cut hp hlt (by omega) (hbig.trans hcut))
      have hnew : m + 1 + d (tensorSpace Q T) ≤ d (tensorSpace Q S) := by omega
      nlinarith only [hnew,hIH]

end Incidence
