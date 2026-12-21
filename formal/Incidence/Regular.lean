module

public import Incidence.Reserves

/-! # Thinning a group at a fixed exponential rate -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}

def regular (X : Finset E) (c : ℝ) :=
  ∀ Y ⊆ X, Y.Nonempty → Real.log (size Y) - c*r (sp Y) ≤ Real.log (size X) - c*r (sp X)

omit [FiniteDimensional ℂ E] in
theorem thin (live : U.Nonempty) (pos : 0 ≤ c) :
    ∃ X ⊆ U, X.Nonempty ∧ regular X c ∧
        Real.log (size U) ≤ Real.log (size X) + c*r (sp U) := by
  let T := U.powerset.filter fun Y => Y.Nonempty
  have ut : U ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,live⟩
  let f := fun Y : Finset E => Real.log (size Y) - c*r (sp Y)
  obtain ⟨X,hx,best⟩ := exists_max_image T f ⟨_,ut⟩
  obtain ⟨sub,n⟩ := mem_filter.mp hx
  have xu := mem_powerset.mp sub
  refine ⟨X,xu,n,fun Y sy ny => best Y (mem_filter.mpr
      ⟨mem_powerset.mpr (sy.trans xu),ny⟩),?_⟩
  have m := best U ut
  unfold f at m
  linarith [mul_nonneg pos (show 0 ≤ r (sp X) from Nat.cast_nonneg _)]

omit [FiniteDimensional ℂ E] [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem trim (live : U.Nonempty) (np : 0 ≤ n) (large : n ≤ Real.log (size U)) :
    ∃ X ⊆ U, X.Nonempty ∧ n ≤ Real.log (size X) ∧ Real.log (size X) ≤ n+Real.log 2 := by
  have ok : ⌈Real.exp n⌉₊ ≤ U.card := Nat.ceil_le.mpr
    ((Real.le_log_iff_exp_le (size_pos live)).mp large)
  obtain ⟨X,hx,card⟩ := exists_subset_card_eq ok
  have lo : Real.exp n ≤ size X := by unfold size; rw [card]; exact Nat.le_ceil _
  have g : 0 < size X := (Real.exp_pos _).trans_le lo
  have top : size X ≤ Real.exp n*2 := by
    unfold size
    rw [card]
    linarith [Nat.ceil_lt_add_one (Real.exp_pos n).le,Real.one_le_exp_iff.mpr np]
  have x := Real.log_le_log g top
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at x
  exact ⟨X,hx,card_pos.mp (Nat.cast_pos.mp g),(Real.le_log_iff_exp_le g).mpr lo,x⟩

omit [FiniteDimensional ℂ E] in
theorem regular.bound (good : regular X c)
    (low : h ≤ c * (r (sp X) - r (sp (inside X W)))) :
    size (inside X W) ≤ 1/Real.exp h * size X := by
  by_cases live : (inside X W).Nonempty
  · have g := good (inside X W) (filter_subset _ _) live
    have cp : 0 < size X := (size_pos live).trans_le (size_mono (filter_subset _ _))
    rw [one_div,inv_mul_eq_div,← Real.log_le_log_iff (size_pos live)
      (div_pos cp (Real.exp_pos _)),Real.log_div cp.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith
  rw [not_nonempty_iff_eq_empty.mp live]
  simp only [size,card_empty,Nat.cast_zero]
  positivity

omit [FiniteDimensional ℂ E] in
theorem sp_inside (X : Finset E) (W : Space E) : sp (inside X W) ≤ W := by
  exact span_le.mpr (fun x hx => (mem_filter.mp hx).2)

theorem regular.proper (good : regular X c) (cp : 0 < c) (bd : 1/Real.exp c ≤ a)
    (miss : ¬ sp X ≤ W) : size (inside X W) ≤ a*size X := by
  have s : sp (inside X W) < sp X := lt_of_le_not_ge
    (sp_mono (filter_subset _ _)) (fun e => miss (e.trans (sp_inside _ _)))
  have g : r (sp (inside X W)) + 1 ≤ r (sp X) := by
    unfold r d
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt s
  exact (good.bound (h:=c) (by nlinarith)).trans
    (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _))

theorem regular.sparse (good : regular X c) (cp : 0 < c)
    (hp : 1 < p) (e : 3*Real.log p ≤ c * (η/2*p)) : SparseSpan p η X := by
  intro W _ small
  have sub : r (sp (inside X W)) ≤ r W :=
    Nat.cast_le.mpr (Submodule.finrank_mono (sp_inside _ _))
  have g : 3*Real.log p ≤ c * (r (sp X) - r (sp (inside X W))) :=
    e.trans (mul_le_mul_of_nonneg_left (by linarith) cp.le)
  have f := good.bound g
  have eq : Real.exp (3*Real.log p) = p^3 := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log (one_pos.trans hp)]
  rwa [eq] at f

end Incidence.Groups
