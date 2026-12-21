module

public import Incidence.Ramp

/-! # Choosing a controlling space of maximum dimension
For a proper extension R the loss has paid the entire allowance.
If there is no such extension we use V itself and charge its slack
to every failed pivot. No maximum over entropy values is needed. -/

@[expose] public section
noncomputable section
namespace Incidence
open Module Submodule
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

abbrev Space (F : Type*) [AddCommGroup F] [Module ℂ F] := Submodule ℂ F
abbrev d (W : Space E) : ℕ := finrank ℂ W
abbrev r (W : Space E) : ℝ := d W

def score (H : Space E → ℝ) (V W : Space E) : ℝ :=
  H ⊥ - H W - 8/3 * (r W - r V)

/-- The invariant for every enlargement by at most q dimensions. -/
def valid (H : Space E → ℝ) (q : ℕ) (V : Space E) (L : ℝ) : Prop :=
  ∀ W, V ≤ W → d W ≤ d V + q → score H V W ≤ L

omit [FiniteDimensional ℂ E] in
theorem valid_bot (H : Space E → ℝ) (q : ℕ)
    (hf : ∀ W, H ⊥ - H W ≤ r W + 2) : valid H q ⊥ 2 := by
  intro W _ _
  have hw : 0 ≤ r W := Nat.cast_nonneg _
  have hz : r (⊥ : Space E) = 0 := by simp [r,d]
  unfold score
  linarith [hf W]

theorem maximum_dimension (P : Space E → Prop) (h : ∃ W, P W) :
    ∃ R, P R ∧ ∀ W, P W → d W ≤ d R := by
  have hf : (d '' {W | P W}).Finite := by
    apply (Set.finite_Iic (finrank ℂ E)).subset
    rintro _ ⟨W, _, rfl⟩
    exact W.finrank_le
  obtain ⟨W,hW⟩ := h
  obtain ⟨_, ⟨R,hR,rfl⟩, hmax⟩ := Set.exists_max_image _ id hf
    ⟨_,W,hW,rfl⟩
  exact ⟨R,hR,fun U hU => hmax _ ⟨U,hU,rfl⟩⟩

theorem find_closure (H : Space E → ℝ) (T q : ℕ) (V : Space E) (σ e : ℝ)
    (time : Timing (finrank ℂ E) T q e) (ht : d V < T+q) (hs : 0 < σ)
    (hm : ∀ W, H ⊥ - H W ≤ r W + 2)
    (hsub : ∀ R S, r R + q ≤ (finrank ℂ E:ℝ)-e → d (R ⊔ S) ≤ d R + q + 1 →
      H (R ⊔ S) ≤ H R + H S - H (R ⊓ S) + σ/2)
    (hi : valid H q V (allowance T q σ (d V))) :
    ∃ (R : Space E) (s : ℝ), V ≤ R ∧ 0 ≤ s ∧ r R + q ≤ (finrank ℂ E:ℝ)-e ∧
        allowance T q σ (d V) - s + rate (stepLoss T q (d V)) * (r R - r V) ≤ H ⊥ - H R ∧
        ∀ x : E, x ∉ R →
          H R - H (R ⊔ ℂ ∙ x) ≤ σ/2 + stepLoss T q (d V) + s →
          valid H q (V ⊔ ℂ ∙ x) (allowance T q σ (d V+1)) := by
  let L := allowance T q σ (d V)
  let v := stepLoss T q (d V)
  let P (W : Space E) := V ≤ W ∧
    (W = V ∨ L + rate v * (r W - r V) ≤ H ⊥ - H W)
  obtain ⟨R,⟨hVR,hcost⟩,hmax⟩ := maximum_dimension P ⟨V,le_rfl,Or.inl rfl⟩
  have hr : r R + q ≤ (finrank ℂ E:ℝ)-e :=
    time.small ht hs (hcost.imp (congrArg d) fun w => w.trans (hm _))
  have claim : ∃ s : ℝ, 0 ≤ s ∧ L-s+rate v*(r R-r V) ≤ H ⊥ - H R ∧
      ∀ W, V ≤ W → W ≤ R → d W ≤ d V + q → score H V W ≤ L-s := by
    rcases hcost with rfl|cost
    · have h0 := hi _ le_rfl (Nat.le_add_right _ _)
      refine ⟨L-score H R R,sub_nonneg.mpr h0,?_,?_⟩
      · simp [score]
      intro W lo up _
      rw [le_antisymm up lo]
      simp
    · exact ⟨0,le_rfl,by simpa only [sub_zero] using cost,
        fun W he _ hd => by rw [sub_zero]; exact hi W he hd⟩
  obtain ⟨s,hs₀,loss,cmp⟩ := claim
  refine ⟨R,s,hVR,hs₀,hr,loss,?_⟩
  intro x hx hgood S hVS hsize
  have hxV : x ∉ V := fun hxV => hx (hVR hxV)
  have hxS : ℂ ∙ x ≤ S := le_sup_right.trans hVS
  have hxR : R ⊔ ℂ ∙ x ≤ R ⊔ S := sup_le_sup_left hxS R
  have hVdim : d (V ⊔ ℂ ∙ x) = d V + 1 := finrank_sup_span_singleton hxV
  have hRdim : d (R ⊔ ℂ ∙ x) = d R + 1 := finrank_sup_span_singleton hx
  have hlarge : d R + 1 ≤ d (R ⊔ S) := hRdim ▸ finrank_mono hxR
  have hsum : d (R ⊔ S) + d (R ⊓ S) = d R + d S :=
    finrank_sup_add_finrank_inf_eq R S
  have hVi : V ≤ R ⊓ S := le_inf hVR (le_sup_left.trans hVS)
  have hweak : d V ≤ d (R ⊓ S) := finrank_mono hVi
  have hcap : d (R ⊓ S) ≤ d V + q := by omega
  have hlimit : d (R ⊔ S) ≤ d R + q + 1 := by omega
  have hcmp := cmp _ hVi inf_le_left hcap
  have hmod := hsub R S hr hlimit
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr time.count
  have step : L + σ + v ≤ allowance T q σ (d V+1) := allowance_step σ hq T _
  by_contra! hbad
  have hrel : r (R ⊔ S) + r (R ⊓ S) = r R + r S := by
    unfold r
    exact_mod_cast hsum
  have hrel' : r (V ⊔ ℂ ∙ x) = r V + 1 := by
    unfold r
    exact_mod_cast hVdim
  have hdrop : 8/3 * (r (R ⊔ S) - r R - 1) + σ/2 + v + s <
      H R - H (R ⊔ S) := by
    unfold score at hcmp hbad
    linarith only [hbad,hcmp,hrel,hrel',hmod,step]
  by_cases hj : d R + 2 ≤ d (R ⊔ S)
  · have hadd : r R + 2 ≤ r (R ⊔ S) := by
      unfold r
      exact_mod_cast hj
    have low : 0 ≤ 8/3 - v := by
      have up : v ≤ 10/7 := (step_range T (d V) hq).2
      linarith
    have hnext : P (R ⊔ S) := by
      refine ⟨hVR.trans le_sup_left,Or.inr ?_⟩
      have z := mul_nonneg low (show 0 ≤ r (R ⊔ S) - r R - 2 by linarith)
      unfold rate at loss ⊢
      linarith only [loss,hdrop,z,hs]
    have := hmax _ hnext
    omega
  · have heq : R ⊔ ℂ ∙ x = R ⊔ S :=
      eq_of_le_of_finrank_le hxR (show d (R ⊔ S) ≤ d (R ⊔ ℂ ∙ x) by omega)
    rw [heq] at hgood
    have heqr : r (R ⊔ S) = r R + 1 := by
      unfold r
      rw [← heq, hRdim]
      push_cast
      rfl
    change H R - H (R ⊔ S) ≤ σ/2 + v + s at hgood
    linarith only [hdrop,hgood,heqr]

end Incidence

