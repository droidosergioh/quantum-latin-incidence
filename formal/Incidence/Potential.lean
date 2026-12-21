module

public import Incidence.Volume

/-! # A bounded potential
Use a near maximizer among the nonsingular contractions. Attainment
and a uniform bound for ill-conditioned determinants are unnecessary. -/

@[expose] public section
noncomputable section
namespace Incidence.Balance
open Module Submodule Finset
open scoped Classical

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {v : ι → E} {A : Finset ι}
    {T U : E →ₗ[ℂ] E} {a ε : ℝ} {w : ι → ℝ}

def score (A : Finset ι) (v : ι → E) (w : ι → ℝ) (a : ℝ) (T : E →ₗ[ℂ] E) :=
  (∑ i ∈ A, w i * shrink T (v i)) + a * Real.log ‖T.det‖

omit [FiniteDimensional ℂ E] in
theorem Good.comp (u : Good U) (t : Good T) : Good (U ∘ₗ T) :=
  ⟨by rw [LinearMap.det_comp]; exact mul_ne_zero u.nonsing t.nonsing,
   fun x => (u.contract _).trans (t.contract x)⟩

omit [FiniteDimensional ℂ E] in
theorem increment (u : Good U) (t : Good T) :
    score A v w a (U ∘ₗ T) - score A v w a T =
      (∑ i ∈ A, w i * shrink U (T (v i))) + a * Real.log ‖U.det‖ := by
  have eq : ∑ i ∈ A, w i * shrink (U ∘ₗ T) (v i) =
      (∑ i ∈ A, w i * shrink T (v i)) + (∑ i ∈ A, w i * shrink U (T (v i))) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [shrink,LinearMap.comp_apply]
    ring
  unfold score
  rw [eq,LinearMap.det_comp,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr u.nonsing)
    (norm_ne_zero_iff.mpr t.nonsing)]
  ring

theorem uniform_shrink (A : Finset ι) (v : ι → E) :
    ∃ M : ℝ, ∀ S ⊆ A, LinearIndepOn ℂ v (S : Set ι) →
      ∀ T : E →ₗ[ℂ] E, Good T →
        (∑ i ∈ S, shrink T (v i)) + Real.log ‖T.det‖ ≤ M := by
  let L := A.powerset.filter fun S : Finset ι => LinearIndepOn ℂ v (S : Set ι)
  have ex : ∀ S : {S // S ∈ L}, ∃ M : ℝ, ∀ T : E →ₗ[ℂ] E, Good T →
      (∑ i ∈ S.val, shrink T (v i)) + Real.log ‖T.det‖ ≤ M :=
    fun S => independent_shrink (mem_filter.mp S.property).2
  choose M h using ex
  obtain ⟨U,hu⟩ := (Set.finite_range M).bddAbove
  refine ⟨U,fun S sub ind T t => ?_⟩
  let z : {S // S ∈ L} := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,ind⟩⟩
  exact (h z T t).trans (hu (Set.mem_range_self z))

theorem bounded (ha : 0 ≤ a) (sp : spread A v w a) :
    BddAbove (score A v w a '' {T | Good T}) := by
  obtain ⟨M,h⟩ := uniform_shrink A v
  refine ⟨a*M,?_⟩
  rintro _ ⟨T,ok,rfl⟩
  change Good T at ok
  obtain ⟨S,sub,ind,cmp⟩ := pack ha sp (f := fun i => shrink T (v i))
      (fun i _ => ok.nonnegative _)
  have z := mul_le_mul_of_nonneg_left (h S sub ind T ok) ha
  unfold score
  linarith

theorem stable (ha : 0 ≤ a) (sp : spread A v w a) (he : 0 < ε) :
    ∃ T : E →ₗ[ℂ] E, Good T ∧ ∀ U : E →ₗ[ℂ] E, Good U →
      (∑ i ∈ A, w i * shrink U (T (v i))) + a * Real.log ‖U.det‖ ≤ ε := by
  let P := score A v w a '' {T | Good T}
  have non : P.Nonempty := ⟨_,LinearMap.id,Good.id,rfl⟩
  obtain ⟨_,⟨T,t,rfl⟩,high⟩ := exists_lt_of_lt_csSup non
    (sub_lt_self (sSup P) he)
  refine ⟨T,t,fun U u => ?_⟩
  have top : score A v w a (U ∘ₗ T) ≤ sSup P :=
    le_csSup (bounded ha sp) ⟨_,u.comp t,rfl⟩
  rw [← increment u t]
  linarith

end Incidence.Balance
