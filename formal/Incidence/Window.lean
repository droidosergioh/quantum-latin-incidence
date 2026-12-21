module

public import Incidence.Mass
public import Incidence.Engine

/-! # The finite argument with explicit projective entropy
Only the early small-loss estimate, bounds on point counts and
numerical inequalities enter. In particular no entropy inequality
for intersections, for lists, or for late pivots is assumed. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule Finset
open scoped Classical

structure Window (D T q : ℕ) (p σ b e w : ℝ) : Prop where
  base : 1 < p
  ambient : (D:ℝ) ≤ p^2
  positive : 0 < σ
  keep : 0 < b
  cap : b ≤ 1
  tolerance : 1 ≤ e
  count : 1 ≤ q
  budget : w < q
  timing : Timing D T q e
  list : Real.log 4 + (D:ℝ)*max (Real.log (1/b)-Real.log p) 0 ≤ e/2*Real.log p

variable {E Y : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {R K : Space E} {A X : Finset E} {D T q : ℕ} {p σ b e w : ℝ}

structure Sample (X A : Finset E) (D T q : ℕ) (p σ b e w : ℝ) : Prop where
  nonempty : A.Nonempty
  fee : 3*b*size X*Real.log (size A) < size A*(e/2*Real.log p)
  thin : ∀ S : Space E, r S ≤ (D:ℝ)-e+1 →
    size (inside A S) ≤ b*size X ∧
    size (inside A S)*Real.log (size A) ≤ σ/2*(size A*Real.log p) ∧
    (D:ℝ)*(size (inside A S)*Real.log (size A)) ≤ e*(size A*Real.log p)
  upper : Real.log (size A) / Real.log p + e < 8/9*q + 10/7*((D:ℝ) - T - e)
  lower : (D:ℝ) + e + 2 + σ*((T:ℝ)+q) + (8/9+3/7)*q + 5/3*w ≤ Real.log (size A) / Real.log p + T

def light (X A : Finset E) (q : ℕ) (p σ b : ℝ) :=
  ∀ R : Space E, d R ≤ finrank ℂ E - q →
    b * size X ≤ size (A.filter fun x =>
      x ∉ R ∧ entropy p A R - entropy p A (ray R x) ≤ σ/2)

theorem finite_laws (h : Window (finrank ℂ E) T q p σ b e w)
    (mass : Mass p X) (s : Sample X (inside X K) (finrank ℂ E) T q p σ b e w)
    (z : light X (inside X K) q p σ b) :
    Laws X K (entropy p (inside X K)) T q σ b e w := by
  have a := mass.mono (show inside X K ⊆ X from filter_subset _ _)
  have pos := Info.normalizer h.base s.nonempty
  have start := a.initial s.nonempty
  refine ⟨h.timing,a.fibre h.base h.ambient s.nonempty,?_,?_,?_,?_,
    by rw [start]; exact s.upper,by rw [start]; exact s.lower⟩
  · intro R S sm d0
    have e2 : r (R ⊔ S) ≤ r R+q+1 := by unfold r; exact_mod_cast d0
    have range : r (R ⊔ S) ≤ (finrank ℂ E:ℝ)-e+1 := by unfold r at *; linarith
    have err : errorAt p (inside X K) (R ⊔ S) ≤ σ/2 :=
      (div_le_iff₀ pos).mpr (s.thin _ range).2.1
    linarith [projected_submodular h.base (inside X K) R S]
  · intro R sm
    have d0 : (d R:ℝ)+q ≤ finrank ℂ E := by unfold r at sm; linarith [h.tolerance]
    have dim : d R + q ≤ finrank ℂ E := by exact_mod_cast d0
    have v := z R (by omega)
    refine v.trans (size_mono ?_)
    intro x hx
    obtain ⟨hx',f⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx').1,(mem_filter.mp hx').2,f⟩
  · intro R u hu size limit
    have thin : ∀ S : Space E, R ≤ S → r S ≤ (finrank ℂ E:ℝ)-e+1 →
        Incidence.size (inside (inside X K) S) ≤ b*Incidence.size X ∧
        (finrank ℂ E:ℝ) * errorAt p (inside X K) S ≤ e := by
      intro S _ hs
      have f := s.thin S hs
      refine ⟨f.1,?_⟩
      rw [errorAt,← mul_div_assoc,div_le_iff₀ pos]
      exact f.2.2
    have v := late_cost h.base hu size limit thin h.tolerance
    refine le_trans (size_mono ?_) v
    intro x hx
    obtain ⟨hx',hK,f⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx',hK⟩,f⟩
  · intro R limit D count
    have v := list_escape h.base h.keep h.cap s.nonempty h.list s.fee limit D count
    refine v.trans (size_mono ?_)
    intro x hx
    obtain ⟨hx',f⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx').1,(mem_filter.mp hx').2,f⟩

theorem finite_geometry (h : Window (finrank ℂ E) T q p σ b e w)
    (mass : Mass p X) (hX : X.Nonempty) (B : Finset Y) (K : Y → Space E) (hB : B.Nonempty)
    (s : ∀ y ∈ B, Sample X (inside X (K y)) (finrank ℂ E) T q p σ b e w)
    (z : ∀ y ∈ B, light X (inside X (K y)) q p σ b)
    (survive : ∀ t : ℕ, t ≤ T+q → ∀ C ⊆ B, b ^ t * size B ≤ size C →
      r (core K C) ≤ (t:ℝ) + w) : False :=
  bound X B K (fun y => entropy p (inside X (K y))) T q σ b e w hX hB
    h.keep h.cap h.positive h.budget
    (fun y hy => finite_laws h mass (s y hy) (z y hy)) survive

end Incidence

