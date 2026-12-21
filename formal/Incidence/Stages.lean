module

public import Incidence.Peeling

/-! # Iterating the rank-halving stages and counting supports -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Finset
open scoped Classical

variable {ι J : Type*} {T U V : Finset ι} {m d : Finset ι → ℕ} {done : Finset ι → Prop}
    {z h K W B : ℝ} {a b k : ℕ}

def stageCost (z h K : ℝ) := Real.log (h*K+1) + 4*z*h
def stages (K : ℝ) := 1 + Real.log K / Real.log 2

theorem stageCost_nonneg (p : 0 ≤ z) (hh : 0 ≤ h) (kk : 0 ≤ K) :
    0 ≤ stageCost z h K := by
  exact add_nonneg (Real.log_nonneg (by simpa using mul_nonneg hh kk)) (by positivity)

theorem stages_one (kk : 1 ≤ K) : 1 ≤ stages K :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg kk) (Real.log_nonneg (by norm_num)))

theorem stages_mono {x : ℝ} (pos : 0 < x) (le : x ≤ K) : stages x ≤ stages K :=
  add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (Real.log_le_log pos le) (Real.log_nonneg (by norm_num)))

theorem stages_half {x : ℝ} (pos : 0 < x) (le : 2*x ≤ K) :
    1 + stages x ≤ stages K := by
  refine le_trans ?_ (stages_mono (by positivity) le)
  have g : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [stages,stages,Real.log_mul (by norm_num) pos.ne',add_div,div_self g.ne']

theorem Peel.log_stage (p : Peel T m d done z h) (s : U ⊆ T) (live : U.Nonempty)
    (hh : 0 ≤ h) (cap : (m U:ℝ) ≤ K) :
    ∃ V ⊆ U, V.Nonempty ∧ (done V ∨ 2*(m V:ℝ) ≤ m U) ∧
        Real.log (size U) ≤ Real.log (size V) + stageCost z h K := by
  have pos : 0 < (m U:ℝ) := by exact_mod_cast p.rank _ s live
  obtain ⟨V,sub,vn,ok,good⟩ := p.stage s live pos
  refine ⟨V,sub,vn,ok,?_⟩
  have f := (lt_of_lt_of_le zero_lt_one (one_factor p.pos pos (d U)))
  have l := Real.log_le_log (size_pos live) good
  rw [Real.log_mul f.ne' (size_pos vn).ne',factor,Real.log_mul (by positivity)
    (Real.exp_pos _).ne',Real.log_exp] at l
  have bound := p.matrix _ s
  have lg := Real.log_le_log (show (0:ℝ) < d U + 1 by positivity)
    (add_le_add (bound.trans (mul_le_mul_of_nonneg_left cap hh)) (le_refl (1:ℝ)))
  have ez := p.pos
  have c : 4*z*d U/(m U:ℝ) ≤ 4*z*h := by
    rw [div_le_iff₀ pos, mul_assoc (4*z)]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  unfold stageCost
  linarith

theorem Peel.iterate (p : Peel T m d done z h) (s : U ⊆ T) (live : U.Nonempty)
    (hh : 0 ≤ h) (cap : (m U:ℝ) ≤ K) :
    ∃ V ⊆ U, V.Nonempty ∧ done V ∧
        Real.log (size U) ≤ Real.log (size V) + stages (m U) * stageCost z h K := by
  induction hn : m U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    have r := p.rank _ s live
    have k1 : 1 ≤ (m U:ℝ) := by exact_mod_cast r
    have low := stageCost_nonneg p.pos hh ((zero_le_one.trans k1).trans cap)
    obtain ⟨V,sub,vn,ok,good⟩ := p.log_stage s live hh cap
    rcases ok with stop | half
    · exact ⟨V,sub,vn,stop,by
        rw [←hn]
        linarith [le_mul_of_one_le_left low (stages_one k1)]⟩
    have vt := sub.trans s
    have vpos : 0 < (m V:ℝ) := by exact_mod_cast p.rank _ vt vn
    have lt : m V < n := by
      rw [←hn]
      exact_mod_cast (show (m V:ℝ) < m U by linarith)
    obtain ⟨A,av,an,doneA,lg⟩ := ih (m V) lt vt vn (by linarith) rfl
    refine ⟨A,av.trans sub,an,doneA,?_⟩
    have b := mul_le_mul_of_nonneg_right (stages_half vpos half) low
    rw [←hn]
    linarith

theorem Peel.finish (p : Peel T m d done z h) (live : T.Nonempty)
    (hh : 0 ≤ h) (cap : (m T:ℝ) ≤ K) :
    ∃ V ⊆ T, V.Nonempty ∧ done V ∧
        Real.log (size T) ≤ Real.log (size V) + stages K * stageCost z h K := by
  obtain ⟨V,sub,vn,ok,good⟩ := p.iterate Subset.rfl live hh cap
  have vpos : 0 < (m T:ℝ) := by exact_mod_cast p.rank T Subset.rfl live
  exact ⟨V,sub,vn,ok,good.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (stages_mono vpos cap)
      (stageCost_nonneg p.pos hh (vpos.le.trans cap))))⟩

end Incidence.Support
