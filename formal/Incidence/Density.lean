module

public import Incidence.Light

/-! # The common kernel of many incident hyperplanes
We use a bilinear pairing. For a Hermitian pairing the right
inputs may be represented in the conjugate vector space. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module
open scoped Classical

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {X : Finset E} {B C : Finset F} {P : F →ₗ[ℂ] Dual ℂ E} {θ p b w : ℝ} {t : ℕ}

def kernels (P : F →ₗ[ℂ] Dual ℂ E) (y : F) : Space E := LinearMap.ker (P y)
def deg (P : F →ₗ[ℂ] Dual ℂ E) (X : Finset E) (y : F) := size (inside X (kernels P y))
def edges (P : F →ₗ[ℂ] Dual ℂ E) (X : Finset E) (B : Finset F) := ∑ y ∈ B, deg P X y
def rich (P : F →ₗ[ℂ] Dual ℂ E) (X : Finset E) (B : Finset F) (θ : ℝ) :=
  B.filter fun y => θ * size X ≤ deg P X y
def defect (P : F →ₗ[ℂ] Dual ℂ E) (B : Finset F) : ℕ := d (sp B ⊓ P.ker)

theorem rich_count (non : X.Nonempty) (pos : 0 < θ)
    (dense : 2*θ * size X * size B ≤ edges P X B) :
    θ * size B ≤ size (rich P X B θ) := by
  let R := rich P X B θ
  have sub : R ⊆ B := filter_subset _ _
  have small : ∑ y ∈ B \ R, deg P X y ≤ ∑ _y ∈ B \ R, θ * size X := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hb,no⟩ := mem_sdiff.mp hy
    exact le_of_not_ge fun h => no (mem_filter.mpr ⟨hb,h⟩)
  have large : ∑ y ∈ R, deg P X y ≤ ∑ _y ∈ R, size X :=
    sum_le_sum fun _ _ => size_mono (filter_subset _ _)
  have e := add_le_add small large
  rw [sum_sdiff sub,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  have c := mul_le_mul_of_nonneg_right (size_mono (show B \ R ⊆ B from sdiff_subset))
    (mul_pos pos (size_pos non)).le
  apply le_of_mul_le_mul_right _ (size_pos non)
  unfold edges at dense
  change _ ≤ size R * size X
  linarith

theorem core_annihilator (P : F →ₗ[ℂ] Dual ℂ E) (C : Finset F) :
    core (kernels P) C ≤ ((sp C).map P).dualCoannihilator := by
  intro x hx
  have h : sp C ≤ LinearMap.ker (P.flip x) := by
    refine span_le.mpr ?_
    intro y hy
    exact core_le (K := kernels P) (B := C) hy hx
  rw [mem_dualCoannihilator]
  rintro _ ⟨y,hy,rfl⟩
  exact h hy

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem dual_bound (P : F →ₗ[ℂ] Dual ℂ E) (sub : C ⊆ B) :
    d (core (kernels P) C) + d (sp C) ≤ finrank ℂ E + defect P B := by
  have h := finrank_mono (core_annihilator P C)
  have ho := Subspace.finrank_add_finrank_dualCoannihilator_eq ((sp C).map P)
  have s := Submodule.finrank_mono (inf_le_inf_right P.ker (sp_mono sub))
  have p := map_dim P (sp C)
  unfold defect d at *
  omega

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem Mass.logupper (mass : Mass p B) (hp : 1 < p) (sub : C ⊆ B)
    (dim : r (sp C) ≤ p^2) (pos : C.Nonempty) :
    Real.log (size C) ≤ (r (sp C)+2) * Real.log p := by
  have pp := one_pos.trans hp
  have e : size C ≤ p^(d (sp C)+2) := by
    rw [add_comm,pow_add]
    exact (mass.sp_bound sub).trans
      (mul_le_mul dim (pow_le_pow_right₀ hp.le (Nat.sub_le _ _))
        (pow_nonneg pp.le _) (sq_nonneg _))
  have f := Real.log_le_log (size_pos pos) e
  rw [Real.log_pow,Nat.cast_add] at f
  simpa only [Nat.cast_ofNat] using f

theorem survival (hp : 1 < p) (hb : 0 < b) (mass : Mass p B)
    (non : B.Nonempty) (dim : (finrank ℂ E:ℝ) + defect P B ≤ p^2)
    (slack : ((finrank ℂ E:ℝ) + defect P B + 2 - w) * Real.log p +
       (finrank ℂ E:ℝ) * max (Real.log (1/b) - Real.log p) 0 ≤ Real.log (size B))
    (room : t ≤ finrank ℂ E) (sub : C ⊆ B) (many : b^t * size B ≤ size C) :
    r (core (kernels P) C) ≤ (t:ℝ) + w := by
  have rank : r (core (kernels P) C) + r (sp C) ≤ (finrank ℂ E:ℝ) + defect P B :=
    by exact_mod_cast dual_bound P sub
  have hn : 0 ≤ r (core (kernels P) C) := Nat.cast_nonneg _
  have h := mass.logupper hp sub (by linarith)
    (subset_nonempty (pow_pos hb t) non many)
  have c := Real.log_le_log (mul_pos (pow_pos hb t) (size_pos non)) many
  rw [Real.log_mul (pow_pos hb t).ne' (size_pos non).ne',Real.log_pow] at c
  rw [Real.log_div one_ne_zero hb.ne',Real.log_one] at slack
  have comp : (t:ℝ) * (0-Real.log b-Real.log p) ≤
      (finrank ℂ E:ℝ) * max (0-Real.log b-Real.log p) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr room) (le_max_right _ _))
  apply le_of_mul_le_mul_right _ (Real.log_pos hp)
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_pos hp).le]

end Incidence
