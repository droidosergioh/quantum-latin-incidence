module

public import Incidence.Chain
public import Incidence.Code

/-! # Escape from any short list of directions
We include the zero image in the list. The budget for the list and
the complement is measured relative to the original sample, with
no regularity hypothesis on the atomic probabilities. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset Info
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {R K : Space E} {A X : Finset E} {p b e : ℝ} {D k : ℕ}

theorem list_log (hp : 1 < p) (hb : 0 < b) (hi : b ≤ 1) (hk : k ≤ D)
    (room : Real.log 4 + D * max (Real.log (1/b) - Real.log p) 0 ≤ e/2 * Real.log p) :
    Real.log (2 * (2 * (1/b)^(k-1))) ≤ ((k:ℝ) + e/2)*Real.log p := by
  have inv := (one_le_div hb).mpr hi
  have pos := one_pos.trans_le inv
  have cmp : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hD : ((k-1:ℕ):ℝ) ≤ D := cmp.trans (Nat.cast_le.mpr hk)
  have w := mul_le_mul_of_nonneg_right cmp (Real.log_pos hp).le
  have c := (mul_le_mul_of_nonneg_left (le_max_left (Real.log (1/b) - Real.log p) 0)
    (Nat.cast_nonneg (α := ℝ) (k-1))).trans
      (mul_le_mul_of_nonneg_right hD (le_max_right _ _))
  rw [←mul_assoc,show (2:ℝ)*2 = 4 by norm_num,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  linarith

theorem list_escape (hp : 1 < p) (hb : 0 < b) (hi : b ≤ 1)
    (s : A.Nonempty)
    (room : Real.log 4 + (finrank ℂ E:ℝ)*max (Real.log (1/b)-Real.log p) 0 ≤ e/2*Real.log p)
    (small : 3*b*size X*Real.log (size A) < size A*(e/2*Real.log p))
    (large : (finrank ℂ E:ℝ)-r R + e ≤ entropy p A R)
    (D : Finset (Space E)) (count : size D ≤ (1/b)^(finrank ℂ E - (d R + 1))) :
    3*b*size X ≤ size (A.filter fun x => x ∉ R ∧ ray R x ∉ D) := by
  let k := finrank ℂ E - d R
  let M := (1/b)^(k-1)
  have keq : (k:ℝ) = (finrank ℂ E:ℝ)-r R := by
    exact Nat.cast_sub (Submodule.finrank_le R)
  have eq : k - 1 = finrank ℂ E - (d R + 1) := Nat.sub_sub _ _ _
  have ge : 1 ≤ M := one_le_pow₀ ((one_le_div hb).mpr hi)
  have dim : size D ≤ M := by simpa only [M,eq] using count
  have len : size (insert R D) ≤ 2*M := by
    have q : size (insert R D) ≤ size D + 1 := by exact_mod_cast card_insert_le R D
    linarith
  have side := raw_list s (ray R) len (by linarith)
  have map : A.filter (fun x => ray R x ∉ insert R D) =
      A.filter (fun x => x ∉ R ∧ ray R x ∉ D) := by
    ext x
    simp [ray_eq,not_or]
  erw [map] at side
  have short : Real.log (2 * (2 * M)) ≤ ((finrank ℂ E:ℝ)-r R+e/2)*Real.log p := by
    have z := list_log hp hb hi (Nat.sub_le (finrank ℂ E) (d R)) room
    change Real.log (2*(2*M)) ≤ ((k:ℝ)+e/2)*Real.log p at z
    rwa [keq] at z
  have first := mul_le_mul_of_nonneg_left short (size_pos s).le
  have last := (le_div_iff₀ (normalizer hp s)).mp large
  by_contra! h
  have fee := mul_le_mul_of_nonneg_right h.le (log_size_nonneg A)
  linarith only [first,last,side,fee,small]

end Incidence
