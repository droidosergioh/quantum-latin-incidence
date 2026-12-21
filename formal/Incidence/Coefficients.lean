module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exact constants in the variance and dimension estimates -/

@[expose] public section
noncomputable section
namespace Incidence

/-- The gap available for the pair of groups. -/
theorem threshold (γ : ℝ) :
    1145/1241 < γ ↔ (229/72) * (1-γ) < 4*γ/15 := by
  constructor <;> intro <;> linarith

/-- Uniform clipping of all the sampled projection errors, even if a
small exceptional set has very large dimensions. -/
theorem clip {γ δ k h : ℝ} (hg : 0 < γ) (hd : 0 < δ)
    (hk : 0 < k) (hh : h ≤ k) (hu : h ≤ γ + δ) :
    min δ (k-h) ≤ γ * (1-h/k) + (δ/γ) * min (2*δ) (max (k-γ) 0) := by
  have he : 0 ≤ 1 - h/k := sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by simpa using hh))
  have hdg : 0 < δ / γ := div_pos hd hg
  have hmul : k * (1 - h/k) = k-h := by field_simp
  by_cases hkg : k ≤ γ
  · have hpos := mul_nonneg hdg.le (show 0 ≤ min (2*δ) (max (k-γ) 0) by
      exact le_min (by linarith) (le_max_right _ _))
    exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonneg_right hkg he])
  have hgk : γ ≤ k := le_of_not_ge hkg
  rw [max_eq_left (sub_nonneg.mpr hgk)]
  by_cases hbig : γ + 2*δ ≤ k
  · rw [min_eq_left (show 2*δ ≤ k-γ by linarith)]
    have ha : δ ≤ (γ+2*δ) * (1-h/k) := by
      by_cases hn : h ≤ 0
      · have hb : 1 ≤ 1 - h/k := by linarith [div_nonpos_of_nonpos_of_nonneg hn hk.le]
        nlinarith
      have hb : 0 ≤ h/k := div_nonneg (le_of_not_ge hn) hk.le
      nlinarith [mul_le_mul_of_nonneg_right hbig hb]
    apply (min_le_left _ _).trans
    by_cases hz : δ/γ ≤ 1-h/k
    · have h₁ := mul_le_mul_of_nonneg_left hz hg.le
      have h₂ : γ * (δ/γ) = δ := mul_div_cancel₀ _ hg.ne'
      nlinarith
    · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_ge hz) hd.le
      nlinarith
  · rw [min_eq_right (show k-γ ≤ 2*δ by linarith)]
    by_cases hz : δ/γ ≤ 1-h/k
    · apply (min_le_left _ _).trans
      have h₁ := mul_le_mul_of_nonneg_left hz hg.le
      have h₂ : γ * (δ/γ) = δ := mul_div_cancel₀ _ hg.ne'
      nlinarith
    · apply (min_le_right _ _).trans
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hz) (sub_nonneg.mpr hgk)]

/-- Extra saving for cells of small relative overlap. -/
def saving (σ h : ℝ) : ℝ := min (17*σ/15) (max 0 (17*σ/15 + σ/2 - 4*h))

theorem saving_bounds {σ : ℝ} (pos : 0 < σ) (h : ℝ) :
    0 ≤ saving σ h ∧ saving σ h ≤ 17*σ/15 := by
  exact ⟨le_min (by positivity) (le_max_left _ _),min_le_left _ _⟩

theorem saving_cost {σ h : ℝ} (pos : 0 < σ) (active : 0 < saving σ h) :
    4*σ/15 + (25/48) * saving σ h ≤ σ - h := by
  let z := 17*σ/15 + σ/2 - 4*h
  by_cases f : h ≤ σ/8
  · linarith [(saving_bounds pos h).2]
  have zpos : 0 < z := by
    have := lt_of_lt_of_le active (min_le_right _ _)
    change 0 < max (0 : ℝ) z at this
    exact (lt_max_iff.mp this).resolve_left (lt_irrefl _)
  have ub : saving σ h ≤ z :=
    (min_le_right _ _).trans (max_le zpos.le le_rfl)
  unfold z at *
  linarith

end Incidence
