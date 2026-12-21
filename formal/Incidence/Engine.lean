module

public import Incidence.Laws

/-! # The finite incidence contradiction -/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule Finset
open scoped Classical
variable {E Y : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Under the local estimates of Laws, some large subset of the second
set has a common kernel exceeding the proposed bound t+w. This is the
finite contradiction used in Sections 6 and 7. -/
theorem bound (X : Finset E) (B : Finset Y) (K : Y → Space E) (H : Y → Space E → ℝ)
    (T q : ℕ) (σ b e w : ℝ)
    (hX : X.Nonempty) (hB : B.Nonempty)
    (hb : 0 < b) (hb' : b ≤ 1) (hs : 0 < σ) (hq : w < q)
    (h : ∀ y ∈ B, Laws X (K y) (H y) T q σ b e w)
    (mass : ∀ t : ℕ, t ≤ T+q → ∀ C ⊆ B, b ^ t * size B ≤ size C →
      r (core K C) ≤ (t:ℝ) + w) : False := by
  have build : ∀ t : ℕ, t ≤ T+q →
      ∃ (V : Space E) (C : Finset Y), C ⊆ B ∧ b ^ t * size B ≤ size C ∧
        d V = t ∧ V ≤ core K C ∧ t + (t-T) ≤ d (core K C) ∧
        ∀ y ∈ C, valid (H y) q V (allowance T q σ t) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨⊥, B, fun _ h => h, by simp, ?_, bot_le, by simp, ?_⟩
      · simp [d]
      · intro y hy
        rw [allowance_start σ (h y hy).timing.start]
        exact valid_bot _ _ (h y hy).fibre
    | succ t ih =>
      have ht' : t ≤ T+q := by omega
      obtain ⟨V,C,hCB,hC,hV,hVC,hwide,hval⟩ := ih ht'
      have hnc := subset_nonempty (pow_pos hb t) hB hC
      let good (y : Y) := allowed (K y) (H y) T q σ V
      have hval' : ∀ y ∈ C, valid (H y) q V (allowance T q σ (d V)) := by
        rw [hV]
        exact hval
      have htime : d V < T+q := by omega
      have hw : r (core K C) ≤ r V + w := by
        unfold r
        rw [hV]
        exact mass t ht' _ hCB hC
      have next : ∃ x ∈ X, ∃ C' ⊆ C, b * size C ≤ size C' ∧
          (∀ y ∈ C', good y x) ∧
          (T ≤ t → d (core K C) + 2 ≤ d (core K C')) := by
        by_cases he : t < T
        · have hh : ∀ y ∈ C, b * size X ≤ size (X.filter (good y)) :=
            fun y hy => early_many (h y (hCB hy)) hs V (by omega) (hval' y hy)
          obtain ⟨x,hx,hgood⟩ := average X C hX (fun x y => good y x) b hh
          exact ⟨x,hx,_,filter_subset _ _,hgood,
            fun _ hy => (mem_filter.mp hy).2,fun hl => (he.not_ge hl).elim⟩
        · have hel : T ≤ d V := by omega
          obtain ⟨x,hx,C',hC'C,hcard,hg,hlarge⟩ := late_select X C K hX hnc
            (core K C) rfl b hb hb' good (fun _ _ _ _ hg => hg.1)
            (fun D hd y hy => late_many (h y (hCB hy)) hs V _ hel htime
              (hval' y hy) hVC hw hq D hd)
          exact ⟨x,hx,C',hC'C,hcard,hg,fun _ => hlarge⟩
      obtain ⟨x,_,C',hC'C,hcard,hg,hlarge⟩ := next
      obtain ⟨y,hy⟩ := subset_nonempty hb hnc hcard
      have hd : d (V ⊔ ℂ ∙ x) = t + 1 := by
        rw [← hV]
        exact finrank_sup_span_singleton (hg y hy).2.1
      have hsup : V ⊔ ℂ ∙ x ≤ core K C' := by
        refine le_core.mpr fun y hy => sup_le (hVC.trans (core_le (hC'C hy))) ?_
        exact (span_singleton_le_iff_mem x _).mpr (hg y hy).1
      refine ⟨V ⊔ ℂ ∙ x,C',hC'C.trans hCB,?_,hd,hsup,?_,?_⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hC hb.le).trans hcard
      · have : d (V ⊔ ℂ ∙ x) ≤ d (core K C') := finrank_mono hsup
        omega
      · intro z hz
        rw [← hV]
        exact (hg z hz).2.2
  obtain ⟨_,C,hCB,hC,_,_,hwide,_⟩ := build (T+q) le_rfl
  have hi := mass _ le_rfl C hCB hC
  have hlo : (↑(T+q:ℕ) : ℝ) + q ≤ r (core K C) := by
    have hh : T + q + q ≤ d (core K C) := by omega
    unfold r
    exact_mod_cast hh
  linarith only [hi,hlo,hq]

end Incidence
