module

public import Incidence.SampleRow

/-! # A partial partition in one square -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

def covered {ι : Type*} (P : Finset (Finset ι)) := P.biUnion id

def parcel {ι : Type*} (P : Finset (Finset ι)) (x : ι) :=
  covered (P.filter fun Y => x ∈ Y)

def region (P : Finset (Finset E)) (x : E) := sp (parcel P x)

structure Cover (S : Finset E) (P : Finset (Finset E)) (p γ σ η a : ℝ) : Prop where
  sub : covered P ⊆ S
  disj : (P : Set (Finset E)).PairwiseDisjoint id
  valid : ∀ X ∈ P, Qualified p γ σ η a X

omit [FiniteDimensional ℂ E] [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem in_union (hx : X ∈ P) : X ⊆ covered P :=
  fun _ h => mem_biUnion.mpr ⟨X,hx,h⟩

omit [FiniteDimensional ℂ E] [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem parcel_eq (disj : (P : Set (Finset E)).PairwiseDisjoint id)
    (hx : X ∈ P) (h : x ∈ X) : parcel P x = X := by
  ext y
  constructor
  · intro hy
    obtain ⟨Y,hy,h'⟩ := mem_biUnion.mp hy
    obtain ⟨yp,xy⟩ := mem_filter.mp hy
    have e : Y = X := disj.elim yp hx (fun d => disjoint_left.mp d xy h)
    subst Y
    exact h'
  · intro hy
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hx,h⟩,hy⟩

omit [FiniteDimensional ℂ E] in
theorem Cover.region_eq (cov : Cover S P p γ σ η a)
    (hx : X ∈ P) (h : x ∈ X) : region P x = sp X :=
  congrArg sp (parcel_eq cov.disj hx h)

omit [FiniteDimensional ℂ E] in
theorem Cover.parcel_mem (cov : Cover S P p γ σ η a) (hx : x ∈ covered P) :
    parcel P x ∈ P ∧ x ∈ parcel P x := by
  obtain ⟨X,hp,xi⟩ := mem_biUnion.mp hx
  rw [parcel_eq cov.disj hp xi]
  exact ⟨hp,xi⟩

omit [FiniteDimensional ℂ E] in
theorem Cover.qual (cov : Cover S P p γ σ η a) (hx : x ∈ covered P) :
    Qualified p γ σ η a (parcel P x) := cov.valid _ (cov.parcel_mem hx).1

omit [FiniteDimensional ℂ E] in
theorem Cover.mem_region (cov : Cover S P p γ σ η a) (hx : x ∈ covered P) :
    x ∈ region P x := mem_sp (cov.parcel_mem hx).2

omit [FiniteDimensional ℂ E] in
theorem Cover.total (cov : Cover S P p γ σ η a) (f : E → ℝ) :
    ∑ x ∈ covered P, f x = ∑ X ∈ P, ∑ x ∈ X, f x := sum_biUnion cov.disj

omit [FiniteDimensional ℂ E] in
theorem partition (_loss : 0 < b)
    (take : ∀ U ⊆ S, b ≤ size U → ∃ X ⊆ U, Qualified p γ σ η a X) :
    ∃ P, Cover S P p γ σ η a ∧ size S < size (covered P) + b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : size S < b
    · refine ⟨∅,⟨by simp [covered],by simp,by simp⟩,?_⟩
      simpa [size,covered] using small
    obtain ⟨X,xs,q⟩ := take S Subset.rfl (le_of_not_gt small)
    obtain ⟨P,cov,sz⟩ := ih (S \ X) (sdiff_ssubset xs q.live)
      (fun U us => take U (us.trans sdiff_subset))
    have disj : Disjoint X (covered P) := disjoint_sdiff.mono_right cov.sub
    have notin : X ∉ P := by
      obtain ⟨x,hx⟩ := q.live
      exact fun hp => disjoint_left.mp disj hx (in_union hp hx)
    have eq : covered (insert X P) = X ∪ covered P := biUnion_insert
    refine ⟨insert X P,⟨?_,?_,?_⟩,?_⟩
    · rw [eq]
      exact Finset.union_subset xs (cov.sub.trans sdiff_subset)
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem
        (show X ∉ (P:Set (Finset E)) from notin)]
      exact ⟨cov.disj,fun Y hy => disj.mono_right (in_union hy)⟩
    · intro Y hy
      rcases mem_insert.mp hy with rfl | m
      · exact q
      exact cov.valid _ m
    · have h : size (S \ X) + size X = size S := by
        unfold size
        exact_mod_cast card_sdiff_add_card_eq_card xs
      have g : size (covered (insert X P)) = size X + size (covered P) := by
        unfold size
        rw [eq,card_union_of_disjoint disj,Nat.cast_add]
      linarith

theorem Small.cover (s : Small p n a S A) (bd : Budget p γ σ η a (multiplier a) c)
    (room : γ*p*Real.log p + charge (multiplier a*p) ≤ Real.log n)
    (sz : size S = n^2) :
    ∃ P, Cover S P p γ σ η a ∧ (1-a)*n^2 ≤ size (covered P) := by
  have loss : 0 < a*n^2 := mul_pos s.loss (sq_pos_of_pos s.order)
  obtain ⟨P,cov,covered⟩ := partition loss (fun _ => s.group bd room)
  exact ⟨P,cov,by linarith⟩

end Incidence.Groups
