module

public import Incidence.GroupPairs

/-! # Tolerance choices and the two incompatible pair counts -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter
open scoped Topology

variable {l γ σ θ a b h c p n m k z w u : ℝ}

structure Parameters (l γ σ θ a b h c : ℝ) : Prop where
  target : γ < l
  positive : 0 < σ
  lower : σ < γ
  level : 0 < θ
  scale : 15*θ = 4*σ
  toll : 0 < h
  gap : h < θ
  penalty : 0 < b
  fraction : 0 < a
  strict : a < 1
  room : Room σ a b h
  incidence : 0 < c
  relation : θ*c*(θ/b)^2 = (θ-h)/2*σ^2

theorem tolerances (lt : (229/72)*(1-σ) < h) :
    ∃ b a, 0 < b ∧ 0 < a ∧ a < 1 ∧ Room σ a b h := by
  let b := (h-(229/72)*(1-σ))/2
  have bp : 0 < b := by unfold b; linarith
  have e : ∀ᶠ a : ℝ in 𝓝 0, Room σ a b h := by
    have left : ContinuousAt (fun a : ℝ => (229/72+b)*(1+a)) 0 := by fun_prop
    have right : ContinuousAt (fun a : ℝ => (1-a)^2*((h+(373/72)*σ)*(1-a)-2*σ)) 0 := by fun_prop
    exact left.eventually_lt right (by dsimp [b]; linarith)
  have f : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a,⟨ha,hb⟩,ok⟩ := (f.and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b,a,bp,ha,hb,ok⟩

theorem parameters (large : 1145/1241 < l) :
    ∃ γ σ θ a b h c, Parameters l γ σ θ a b h c := by
  obtain ⟨γ,hg1,hg2⟩ := exists_between large
  obtain ⟨σ,hs1,hs2⟩ := exists_between (show 1145/1241 < min γ 1 from lt_min hg1 (by norm_num))
  obtain ⟨sg,so⟩ := lt_min_iff.mp hs2
  have sp : 0 < σ := by linarith
  let θ := 4*σ/15
  have t0 : (229/72)*(1-σ) < θ := (threshold σ).mp hs1
  obtain ⟨h,start,stop⟩ := exists_between t0
  obtain ⟨b,a,bp,ap,a1,room⟩ := tolerances start
  let c := (θ-h)/2*σ^2 / (θ*(θ/b)^2)
  have hp : 0 < h := by linarith
  have tp := hp.trans stop
  have d : 0 < θ-h := by linarith
  refine ⟨γ,σ,θ,a,b,h,c,hg2,sp,sg,tp,by unfold θ; ring,hp,stop,bp,ap,a1,room,
    by unfold c; positivity,?_⟩
  rw [mul_comm θ c,mul_assoc]
  exact div_mul_cancel₀ _ (by positivity)

theorem Parameters.incompatible (q : Parameters l γ σ θ a b h c)
    (np : 0 < n) (mp : 0 < m) (pp : 0 < p) (e : n ≤ m*p)
    (big : θ ≤ (θ-h)/2*σ*p) (rank : σ*p ≤ k)
    (zp : 0 ≤ z) (deg : b*(z/(n*p)) ≤ θ) (cheap : u < h)
    (low : θ*(n*m*k^2) ≤ n*m*k^2*u + θ*(w+m*(n*k)))
    (high : w ≤ c/p*z^2) : False := by
  have sp := q.positive
  have tp := q.level
  have bp := q.penalty
  have cp := q.incidence
  have gap := sub_pos.mpr q.gap
  have kp := (mul_pos sp pp).trans_le rank
  have cap : z ≤ θ/b*(n*p) := by
    rw [←div_le_iff₀ (mul_pos np pp),le_div_iff₀ bp,mul_comm]
    exact deg
  have diag : θ*(m*(n*k)) ≤ (θ-h)/2*(n*m*k^2) := by
    have f : θ ≤ (θ-h)/2*k := by
      linarith [mul_le_mul_of_nonneg_left rank (show 0 ≤ (θ-h)/2 by positivity)]
    linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ m*(n*k) by positivity)]
  have total : n*n*σ^2*p ≤ n*m*k^2 := by
    have m1 := mul_le_mul_of_nonneg_left e (show 0 ≤ n*σ^2*p by positivity)
    have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos sp pp).le rank 2)
      (mul_pos np mp).le
    linarith
  have main : θ*w ≤ (θ-h)/2*(n*m*k^2) := by
    calc
      _ ≤ θ*(c/p*(θ/b*(n*p))^2) := by
        refine mul_le_mul_of_nonneg_left (high.trans ?_) tp.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp cap 2) (by positivity)
      _ = θ*c*(θ/b)^2 * (n*n*p) := by field_simp
      _ = (θ-h)/2 * (n*n*σ^2*p) := by rw [q.relation]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left total (by positivity)
  have f := mul_lt_mul_of_pos_left cheap (show 0 < n*m*k^2 by positivity)
  linarith only [f,low,diag,main]

end Incidence.Groups
