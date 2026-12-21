module

public import Incidence.Count

/-! # Selecting a common pivot with an extra dimension -/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule Finset
open scoped Classical
variable {E Y Z : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

def core (K : Y → Space E) (B : Finset Y) : Space E := ⨅ y ∈ B, K y

omit [FiniteDimensional ℂ E] in
theorem le_core {K : Y → Space E} {B : Finset Y} {R : Space E} :
    R ≤ core K B ↔ ∀ y ∈ B, R ≤ K y := by
  simp [core, le_iInf_iff]

omit [FiniteDimensional ℂ E] in
theorem core_le {K : Y → Space E} {B : Finset Y} {y : Y} (h : y ∈ B) :
    core K B ≤ K y :=
  le_core.mp le_rfl _ h

theorem size_split (A : Finset Z) (p : Z → Prop) [DecidablePred p] :
    size (A.filter p) + size (A.filter fun z => ¬ p z) = size A := by
  unfold size
  exact_mod_cast card_filter_add_card_filter_not (s := A) p

theorem subset_nonempty {A B : Finset Z} {b : ℝ} (hb : 0 < b) (hB : B.Nonempty)
    (h : b * size B ≤ size A) : A.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp ((mul_pos hb (size_pos hB)).trans_le h))

/-- If every remaining y has many acceptable pivots away from any short
list, a large subset has a common pivot and its common kernel grows by
at least two dimensions. -/
theorem late_select (X : Finset E) (B : Finset Y) (K : Y → Space E)
    (hX : X.Nonempty) (hB : B.Nonempty) (R : Space E)
    (hR : R = core K B) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1)
    (good : Y → E → Prop)
    (hok : ∀ y ∈ B, ∀ x ∈ X, good y x → x ∈ K y)
    (hmany : ∀ D : Finset (Space E),
      size D ≤ (1/b) ^ (finrank ℂ E - (d R + 1)) →
      ∀ y ∈ B, 2*b * size X ≤
        size (X.filter fun x => good y x ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D)) :
    ∃ x ∈ X, ∃ C ⊆ B, b * size B ≤ size C ∧
        (∀ y ∈ C, good y x) ∧ d R + 2 ≤ d (core K C) := by
  by_contra! hno
  let C (x : E) := B.filter fun y => good y x
  let P := X.filter fun x => x ∉ R ∧ 2*b * size B ≤ size (C x)
  let D := P.image fun x => R ⊔ ℂ ∙ x
  have hd : ∀ W ∈ D, d W = d R + 1 := by
    rintro _ hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact finrank_sup_span_singleton (mem_filter.mp hx).2.1
  have hp : ∀ W ∈ D, ∀ U, W ≤ U → d R + 2 ≤ d U →
      b * size B ≤ size (B.filter fun y => W ≤ K y ∧ ¬ U ≤ K y) := by
    intro W hw U hu hdim
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hxX,_,hc⟩ := mem_filter.mp hx
    let A := (C x).filter fun y => U ≤ K y
    have hsmall : size A < b * size B := by
      by_contra! he
      have ha : A ⊆ B := (filter_subset _ _).trans (filter_subset _ _)
      have hg : ∀ y ∈ A, good y x := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
      have hl : U ≤ core K A := le_core.mpr (fun _ h => (mem_filter.mp h).2)
      have hn := hno x hxX A ha he hg
      exact hn.not_ge (hdim.trans (finrank_mono hl))
    have hg : ((C x).filter fun y => ¬ U ≤ K y) ⊆
        (B.filter fun y => (R ⊔ ℂ ∙ x) ≤ K y ∧ ¬ U ≤ K y) := by
      intro y h
      obtain ⟨hy,hne⟩ := mem_filter.mp h
      obtain ⟨hyB,hg⟩ := mem_filter.mp hy
      have hu₀ : R ≤ K y := hR ▸ core_le hyB
      exact mem_filter.mpr ⟨hyB, sup_le hu₀
        ((span_singleton_le_iff_mem x _).mpr (hok y hyB x hxX hg)), hne⟩
    have hparts := size_split (C x) (fun y => U ≤ K y)
    unfold A at hsmall
    linarith only [hparts, hc, hsmall, size_mono hg]
  have hD := count_directions B hB K D (d R) b hb hb' hd hp
  obtain ⟨x,hx,h⟩ := average X B hX
    (fun x y => good y x ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D) (2*b) (hmany D hD)
  obtain ⟨y,hy⟩ := subset_nonempty (by positivity) hB h
  obtain ⟨_,_,hxR,hxD⟩ := mem_filter.mp hy
  apply hxD
  apply mem_image.mpr
  refine ⟨x,mem_filter.mpr ⟨hx,hxR,h.trans (size_mono ?_)⟩,rfl⟩
  intro z hz
  obtain ⟨hzB,hg,_⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzB,hg⟩

end Incidence
