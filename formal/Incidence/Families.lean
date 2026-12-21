module

public import Incidence.FlatMass

/-! # The 1145/1241 upper bound from the quantum Latin square hypotheses -/

@[expose] public section
noncomputable section
namespace Incidence.Arrays
open Filter Finset Module Submodule Support Balance Groups
open scoped Classical InnerProductSpace TensorProduct ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k : ℕ}
variable {X Y : Cell n → E} {f : Fin k → Cell n → E}
    {s t : Cell n} {i j : Fin k} {a p : ℝ}

variable [FiniteDimensional ℂ E] {l : ℝ}
universe u

theorem Family.selected (q : Family f) (ha : 0 < a) (ca : a ≤ 1) :
    ∃ i A L, Selected (points (f i)) A L (parameter n k) n ((k:ℝ)+1) a := by
  obtain ⟨i,cap,d⟩ := q.pick ha ca
  have t := (q.square i).tight
  have dist := (q.square i).distinct
  obtain ⟨L,energy⟩ := q.coupled i
  have sup : totalDegree (points (f i)) ≤ 2*(n:ℝ)^3*parameter n k := by
    have pp := zero_lt_one.trans_le q.param
    refine cap.trans ?_
    gcongr
    linarith
  obtain ⟨A,ref,row⟩ := (q.square i).pick_row q.n_pos sup
  exact ⟨i,A,L,⟨q.param,q.n_pos,ha,ca,t.bound,ref,
      full_mass t energy q.n_pos q.param q.rate dist,d,row⟩,t,(q.square i).size,
      hyperplanes t energy q.n_pos q.param q.rate dist,cap,energy,q.rate⟩

theorem Family.crude (q : Family f) :
    Real.log n ≤ 5100*parameter n k^2 := by
  obtain ⟨i,A,L,s⟩ := q.selected (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  exact s.row.crude s.cells

/-- Uniform in the family, number of squares and ambient complex space. -/
theorem parameter_diverges (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → Cell n → V},
      Family f → B ≤ parameter n k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (force_parameter B)] with n g
  intro V _ _ _ k f q
  exact g _ q.param q.crude

/-- Main asymptotic estimate. For every fixed coefficient above 1145/1241, all
sufficiently large orders obey the strict logarithmic inequality. -/
theorem family_bound (large : 1145/1241 < l) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → Cell n → V},
      Family f → Real.log n < l*parameter n k*Real.log (parameter n k) := by
  obtain ⟨a,ha,ca,upper⟩ := one_square.{u} large
  obtain ⟨B,hB⟩ := eventually_atTop.1 upper
  filter_upwards [parameter_diverges.{u} B] with n big
  intro V _ _ _ k f q
  obtain ⟨_,_,_,s⟩ := q.selected ha ca.le
  exact hB _ (big q) s

end Incidence.Arrays
