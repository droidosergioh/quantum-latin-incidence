module

public import Incidence.Qualification

/-! # A single reference row for all the extractions in the chosen square -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}

/-- One row suffices. The last two upper bounds allow a fixed factor of slack. -/
structure Small (p n a : ℝ) (S A : Finset E) : Prop where
  parameter : 1 ≤ p
  order : 0 < n
  loss : 0 < a
  fraction : a ≤ 1
  frame : Bound id S n
  ref : Reference A
  mass : Mass p S
  bill : a * (rankOf proj S:ℝ) ≤ 2*n*p
  total : ∑ x ∈ S, size (supp id A x) ≤ 2*n^2*p

def multiplier (a : ℝ) := 10/a^2

theorem multiplier_pos (ha : 0 < a) : 0 < multiplier a := by
  unfold multiplier
  positivity

theorem multiplier_cap (ha : 0 < a) (ca : a ≤ 1) (hp : 1 ≤ p) :
    2 ≤ multiplier a * p ∧ (⌈4*p/a⌉₊:ℝ) ≤ multiplier a * p := by
  have g : a^2 ≤ 1 := by nlinarith
  have l : 1 ≤ p/a := (le_div_iff₀ ha).mpr (by linarith)
  have f : 5*p/a ≤ multiplier a*p := by
    unfold multiplier
    field_simp
    nlinarith
  have cp := Nat.ceil_lt_add_one (show 0 ≤ 4*p/a from div_nonneg
    (by linarith) ha.le)
  rw [mul_div_assoc] at f cp ⊢
  constructor <;> linarith

omit [FiniteDimensional ℂ E] in
theorem Small.row_marks (s : Small p n a S A) (sub : U ⊆ S) (big : a*n^2 ≤ size U) :
    ∃ B ⊆ U, a*n^2 ≤ 2*size B ∧ ∀ x ∈ B, (supp id A x).card ≤ ⌈4*p/a⌉₊ := by
  let k := ⌈4*p/a⌉₊
  let B := U.filter fun x => (supp id A x).card ≤ k
  let Z := U.filter fun x => ¬ (supp id A x).card ≤ k
  have eq : size B + size Z = size U := by
    unfold size B Z
    exact_mod_cast card_filter_add_card_filter_not (s:=U) (fun x => (supp id A x).card ≤ k)
  have zs : Z ⊆ S := (filter_subset _ _).trans sub
  have g : size Z * (4*p/a) ≤ 2*n^2*p := by
    have z : ∀ x ∈ Z, 4*p/a ≤ size (supp id A x) :=
      fun x hx => (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hx).2))
    have cap : ∑ x ∈ Z, size (supp id A x) ≤ 2*n^2*p :=
      (sum_le_sum_of_subset_of_nonneg zs (fun _ _ _ => Nat.cast_nonneg _)).trans s.total
    simpa [size] using (sum_le_sum z).trans cap
  rw [←mul_div_assoc,div_le_iff₀ s.loss] at g
  have h : 2*size Z ≤ a*n^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < p by linarith [s.parameter])
    linarith
  exact ⟨B,filter_subset _ _,by linarith,fun x hx => (mem_filter.mp hx).2⟩

theorem Small.extract (s : Small p n a S A) (sub : U ⊆ S) (big : a*n^2 ≤ size U) :
    ∃ V ⊆ U, V.Nonempty ∧ r (sp V) ≤ multiplier a * p ∧
        Real.log n ≤ Real.log (size V) + charge (multiplier a*p) := by
  have hp := s.parameter
  have pp := zero_lt_one.trans_le hp
  have ha := s.loss
  have np := s.order
  obtain ⟨B,bu,many,cap⟩ := s.row_marks sub big
  obtain ⟨hh,kh⟩ := multiplier_cap ha s.fraction hp
  have kp : 0 < ⌈4*p/a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have bs := bu.trans sub
  have cost : 2*n*(rankOf (matrices id) B:ℝ) < multiplier a*p*size B := by
    have g : a*(rankOf (matrices id) B:ℝ) ≤ 2*n*p :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rank_mono proj bs)) ha.le).trans s.bill
    have e : multiplier a * a^2 = 10 := div_mul_cancel₀ _ (by positivity)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    have m := mul_le_mul_of_nonneg_left many pp.le
    linarith [congrArg (fun x : ℝ => x*p*size B) e,
      mul_le_mul_of_nonneg_left g (show 0 ≤ a*n by positivity),
      show 0 < a*n^2*p by positivity]
  obtain ⟨V,vb,l,dim,_,lg⟩ := marked_bound s.ref (s.frame.mono bs) np hh kp kh cost cap
  have e : sp V = block id V := by rw [block,Set.image_id,sp]
  exact ⟨V,vb.trans bu,l,by rw [e]; exact (Nat.cast_le.mpr dim).trans kh,lg⟩

theorem Small.group (s : Small p n a S A) (bd : Budget p γ σ η a (multiplier a) c)
    (room : γ*p*Real.log p + charge (multiplier a*p) ≤ Real.log n)
    (sub : U ⊆ S) (big : a*n^2 ≤ size U) :
    ∃ X ⊆ U, Qualified p γ σ η a X := by
  obtain ⟨V,vu,l,dim,lg⟩ := s.extract sub big
  obtain ⟨X,xv,qual⟩ := qualify bd l (s.mass.mono (vu.trans sub)) (by linarith) dim
  exact ⟨X,xv.trans vu,qual⟩

end Incidence.Groups
