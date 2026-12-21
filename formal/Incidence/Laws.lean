module

public import Incidence.Select

/-! # Finite hypotheses of the incidence argument

For H the entropy of projection of a uniform neighbour, the two estimates
on single directions and the estimate on short lists are the analytic
inputs. They are verified in the later modules.
-/

@[expose] public section
noncomputable section
namespace Incidence

open Module Submodule Finset
open scoped Classical
variable {E Y Z : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

def allowed (K : Space E) (H : Space E → ℝ) (T q : ℕ) (σ : ℝ)
    (V : Space E) (x : E) : Prop :=
  x ∈ K ∧ x ∉ V ∧ valid H q (V ⊔ ℂ ∙ x) (allowance T q σ (d V+1))

/-- Each inequality is local to one neighbour set, independent of how any
sequence of choices will be made. The parameter e is a tolerance in units
of dimension and w bounds the accumulated dimension excess. -/
structure Laws (X : Finset E) (K : Space E) (H : Space E → ℝ)
    (T q : ℕ) (σ b e w : ℝ) : Prop where
  timing : Timing (finrank ℂ E) T q e
  fibre : ∀ R, H ⊥ - H R ≤ r R + 2
  submod : ∀ R S, r R + q ≤ (finrank ℂ E:ℝ)-e →
    d (R ⊔ S) ≤ d R + q + 1 → H (R ⊔ S) ≤ H R + H S - H (R ⊓ S) + σ/2
  light : ∀ R : Space E, r R + q ≤ (finrank ℂ E:ℝ)-e →
    b * size X ≤ size (X.filter fun x =>
      x ∈ K ∧ x ∉ R ∧ H R - H (R ⊔ ℂ ∙ x) ≤ σ/2)
  chain : ∀ R : Space E, ∀ u : ℝ, 0 ≤ u →
    1 ≤ (finrank ℂ E:ℝ) - r R - e →
    H R + e < (10/7 + u) * ((finrank ℂ E:ℝ) - r R - e) →
    size (X.filter fun x =>
      x ∈ K ∧ (x ∈ R ∨ 10/7 + u < H R - H (R ⊔ ℂ ∙ x))) ≤ b * size X
  list : ∀ R : Space E, (finrank ℂ E:ℝ) - r R + e ≤ H R →
    ∀ D : Finset (Space E), size D ≤ (1/b) ^ (finrank ℂ E - (d R + 1)) →
    3*b * size X ≤ size (X.filter fun x =>
      x ∈ K ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D)
  upper : H ⊥ + e < 8/9*q + 10/7 * ((finrank ℂ E:ℝ) - T - e)
  lower : (finrank ℂ E:ℝ) + e + 2 + σ*((T:ℝ)+q) + (8/9+3/7)*q + 5/3*w ≤ H ⊥ + T
variable {X : Finset E} {K : Space E} {H : Space E → ℝ}
    {T q : ℕ} {σ b e w : ℝ}

theorem early_many (P : Laws X K H T q σ b e w) (hs : 0 < σ)
    (V : Space E) (he : d V < T) (hi : valid H q V (allowance T q σ (d V))) :
    b * size X ≤ size (X.filter (allowed K H T q σ V)) := by
  obtain ⟨R,s,hVR,hs₀,hsm,_,hgood⟩ :=
    find_closure H T q V σ e P.timing (by omega) hs P.fibre P.submod hi
  refine (P.light R hsm).trans (size_mono ?_)
  intro x hx
  obtain ⟨hxX,hK,hR,hdrop⟩ := mem_filter.mp hx
  have v := (step_range T (d V) (Nat.cast_pos.mpr P.timing.count)).1
  exact mem_filter.mpr ⟨hxX, hK, fun h => hR (hVR h),hgood x hR (by linarith)⟩

theorem late_few (P : Laws X K H T q σ b e w) (hs : 0 < σ)
    (V : Space E) (he : T ≤ d V) (ht : d V < T + q)
    (hi : valid H q V (allowance T q σ (d V))) :
    size (X.filter fun x => x ∈ K ∧ ¬ allowed K H T q σ V x) ≤ b * size X := by
  obtain ⟨R,s,hVR,hs₀,hsm,hcost,hgood⟩ :=
    find_closure H T q V σ e P.timing ht hs P.fibre P.submod hi
  have hdim : 1 ≤ (finrank ℂ E:ℝ)-r R-e := by
    have qpos : 1 ≤ (q:ℝ) := by exact_mod_cast P.timing.count
    linarith
  have hslack : H R + e < (10/7 + s) * ((finrank ℂ E:ℝ) - r R - e) := by
    have h₁ := mul_le_mul_of_nonneg_left hdim hs₀
    have h₂ : r V ≤ r R := Nat.cast_le.mpr (finrank_mono hVR)
    rw [allowance_late σ he,rate,stepLoss,ite_eq_right (not_lt.mpr he)] at hcost
    have h₃ : 0 ≤ σ * d V := mul_nonneg hs.le (Nat.cast_nonneg _)
    change 2 + σ*r V + (8/9*q+10/7*(r V-T)) - s +
      ((8/3+10/7)/2)*(r R-r V) ≤ _ at hcost
    linarith only [P.upper,h₁,h₂,h₃,hcost]
  refine le_trans (size_mono ?_) (P.chain R s hs₀ hdim hslack)
  intro x hx
  obtain ⟨hxX,hK,hbad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxX,hK,?_⟩
  by_contra! hfail
  apply hbad
  refine ⟨hK, fun h => hfail.1 (hVR h), ?_⟩
  apply hgood x hfail.1
  rw [stepLoss,ite_eq_right (not_lt.mpr he)]
  linarith only [hfail.2, hs]

omit [FiniteDimensional ℂ E] in
theorem late_deficit (P : Laws X K H T q σ b e w) (hs : 0 < σ)
    (V R : Space E) (he : T ≤ d V) (ht : d V < T + q)
    (hi : valid H q V (allowance T q σ (d V))) (hVR : V ≤ R)
    (hw : r R ≤ r V + w) (hq : w < q) :
    (finrank ℂ E:ℝ) - r R + e ≤ H R := by
  have hcap : d R ≤ d V + q := by
    have hh : r R ≤ r V + (q:ℝ) := by linarith only [hw,hq]
    unfold r at hh
    exact_mod_cast hh
  have hcost := hi R hVR hcap
  unfold score at hcost
  rw [allowance_late σ he] at hcost
  have ht' : r V ≤ (T:ℝ) + q := by unfold r; exact_mod_cast ht.le
  have hprod := mul_le_mul_of_nonneg_left ht' hs.le
  linarith only [hcost, ht', hprod, P.lower, hw]

theorem late_many (P : Laws X K H T q σ b e w) (hs : 0 < σ)
    (V R : Space E) (he : T ≤ d V) (ht : d V < T + q)
    (hi : valid H q V (allowance T q σ (d V))) (hVR : V ≤ R)
    (hw : r R ≤ r V + w) (hq : w < q)
    (D : Finset (Space E)) (hd : size D ≤ (1/b) ^ (finrank ℂ E - (d R + 1))) :
    2*b * size X ≤ size (X.filter fun x =>
      allowed K H T q σ V x ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D) := by
  let A := X.filter fun x => x ∈ K ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D
  let F := X.filter fun x => x ∈ K ∧ ¬ allowed K H T q σ V x
  let C := X.filter fun x => allowed K H T q σ V x ∧ x ∉ R ∧ (R ⊔ ℂ ∙ x) ∉ D
  have ha : 3*b * size X ≤ size A :=
    P.list R (late_deficit P hs V R he ht hi hVR hw hq) D hd
  have hf : size F ≤ b * size X := late_few P hs V he ht hi
  have hsub : A ⊆ F ∪ C := by
    intro x hx
    obtain ⟨hxX,hK,hR,hD⟩ := mem_filter.mp hx
    by_cases h : allowed K H T q σ V x
    · exact mem_union_right _ (mem_filter.mpr ⟨hxX,h,hR,hD⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hxX,hK,h⟩)
  have hc : size (F ∪ C) ≤ size F + size C := by
    unfold size
    exact_mod_cast card_union_le F C
  change _ ≤ size C
  linarith only [ha,hf,hc,size_mono hsub]

end Incidence

