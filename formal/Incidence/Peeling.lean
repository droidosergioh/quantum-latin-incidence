module

public import Incidence.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A rank-sensitive deletion stage
At each deletion the rank of the removed part is charged against
a second, decreasing rank. Small-rank parts are eligible to keep.
Large-rank parts consume at least half the initial rank each. -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Finset
open scoped Classical

structure Peel {ι : Type*} (T : Finset ι) (m d : Finset ι → ℕ)
    (done : Finset ι → Prop) (z h : ℝ) : Prop where
  pos : 0 ≤ z
  cap : z ≤ 1/2
  rank : ∀ U ⊆ T, U.Nonempty → 1 ≤ m U
  matrix : ∀ U ⊆ T, (d U:ℝ) ≤ h * m U
  remove : ∀ U ⊆ T, U.Nonempty → ¬ done U →
    ∃ R ⊆ U, R.Nonempty ∧ size R ≤ z * size U ∧ d (U \ R) + m R ≤ d U

variable {ι : Type*} {T U V R : Finset ι} {m d : Finset ι → ℕ} {done : Finset ι → Prop}
    {z h k v w : ℝ} {a b j : ℕ}

def factor (z k : ℝ) (a : ℕ) := (a+1:ℝ) * Real.exp (4*z*a/k)

theorem one_factor (pos : 0 ≤ z) (kn : 0 < k) (a : ℕ) : 1 ≤ factor z k a := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_exp_iff.mpr (by positivity))

theorem factor_small (pos : 0 ≤ z) (kn : 0 < k) (le : b < a) :
    factor z k b + 1 ≤ factor z k a := by
  have cmp : (b:ℝ)+1 ≤ a := by exact_mod_cast le
  have x : 4*z*b/k ≤ 4*z*a/k := by gcongr
  have y : 1 ≤ Real.exp (4*z*a/k) := Real.one_le_exp_iff.mpr (by positivity)
  have f := mul_le_mul cmp (Real.exp_le_exp.mpr x) (Real.exp_pos _).le (Nat.cast_nonneg _)
  unfold factor
  linarith

theorem factor_large (pos : 0 ≤ z) (kn : 0 < k) (big : k < 2*(j:ℝ))
    (le : b+j ≤ a) : Real.exp (2*z) * factor z k b ≤ factor z k a := by
  unfold factor
  rw [←mul_assoc,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · gcongr
    omega
  · have s : (b:ℝ)+j ≤ a := by exact_mod_cast le
    have low : 0 ≤ 2*(a:ℝ)-2*b-k := by linarith
    field_simp
    linarith [mul_nonneg pos low]

theorem retained (pos : 0 ≤ z) (cap : z ≤ 1/2) (low : 0 ≤ v)
    (drop : v-w ≤ z*v) : v ≤ Real.exp (2*z) * w := by
  have m : 0 < 1-z := by linarith
  have e : 1 ≤ Real.exp (2*z)*(1-z) := by
    have h : Real.log (1/(1-z)) ≤ 2*z := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ m]
      nlinarith
    rw [← div_le_iff₀ m]
    exact (Real.log_le_iff_le_exp (by positivity)).mp h
  have w1 : (1-z)*v ≤ w := by linarith
  calc
    v ≤ (Real.exp (2*z)*(1-z))*v := le_mul_of_one_le_left low e
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left w1 (Real.exp_pos _).le

theorem Peel.stage (p : Peel T m d done z h) (s : U ⊆ T) (live : U.Nonempty)
    (kn : 0 < k) :
    ∃ V ⊆ U, V.Nonempty ∧ (done V ∨ 2*(m V:ℝ) ≤ k) ∧
        size U ≤ factor z k (d U) * size V := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases stop : done U
    · exact ⟨U,Subset.rfl,live,Or.inl stop,
        le_mul_of_one_le_left (size_pos live).le (one_factor p.pos kn _)⟩
    obtain ⟨R,sub,n,cost,rank⟩ := p.remove U s live stop
    have r := p.rank _ (sub.trans s) n
    have split : size (U \ R) + size R = size U := by
      unfold size
      exact_mod_cast card_sdiff_add_card_eq_card sub
    have small : U \ R ⊂ U := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun e => by rw [e] at split; linarith [size_pos n]⟩
    have pos : (U \ R).Nonempty := by
      refine card_pos.mp (Nat.cast_pos.mp (show 0 < size (U \ R) from ?_))
      linarith [size_pos live,mul_le_mul_of_nonneg_right p.cap (size_pos live).le]
    obtain ⟨V,hv,vn,ok,good⟩ := ih _ small (sdiff_subset.trans s) pos
    have vu := hv.trans (show U \ R ⊆ U from sdiff_subset)
    by_cases half : 2*(m R:ℝ) ≤ k
    · have cmp := factor_small p.pos kn (show d (U \ R) < d U by omega)
      by_cases keep : size R ≤ size V
      · exact ⟨V,vu,vn,ok,by
          linarith [mul_le_mul_of_nonneg_right cmp (size_pos vn).le]⟩
      have g := good.trans (mul_le_mul_of_nonneg_left (le_of_not_ge keep)
        (le_trans zero_le_one (one_factor p.pos kn _)))
      exact ⟨R,sub,n,Or.inr half,by
        linarith [mul_le_mul_of_nonneg_right cmp (size_pos n).le]⟩
    have large := factor_large p.pos kn (lt_of_not_ge half) rank
    refine ⟨V,vu,vn,ok,?_⟩
    have fee : size U - size (U \ R) ≤ z * size U := by linarith
    refine (retained p.pos p.cap (size_pos live).le fee).trans ?_
    have e := mul_le_mul_of_nonneg_left good (Real.exp_pos (2*z)).le
    rw [←mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_right large (size_pos vn).le)

end Incidence.Support
