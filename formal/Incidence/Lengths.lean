module

public import Incidence.Tuning

/-! # Rounded lengths with a uniform margin
The initial number of pivots adapts to the actual dimension D.
This avoids extracting a convergent subsequence of D/p. -/

@[expose] public section
noncomputable section
namespace Incidence

structure Lengths (D K T q m : ℕ) (p γ δ η M σ : ℝ) : Prop where
  dim : (D:ℝ) ≤ M*p
  ambient : (D:ℝ) + K ≤ p^2
  count : 1 ≤ q
  budget : (δ+10*η)*p < q
  timing : Timing D T q (η*p)
  upper : (γ+η)*p + η*p < 8/9*q + 10/7*((D:ℝ) - T - η*p)
  lower : (D:ℝ) + η*p + 2 + σ*((T:ℝ)+q) + (8/9+3/7)*q + 5/3*((δ+10*η)*p) ≤
     (γ-2*η)*p + T
  cost : 10*η*p ≤ m
  space : ((D-q:ℕ):ℝ) + m ≤ M*p
  available : ((D-q:ℕ):ℝ) + m + 6 + η*p ≤ (γ-2*η)*p
  survive : (D:ℝ) + K + 2 - (δ+10*η)*p + η*p/4 ≤ (γ-2*η)*p

variable {γ δ c ρ η M σ u α A Z β p : ℝ} {D K : ℕ}

theorem Tuning.lengths (h : Tuning γ δ c ρ η M σ u α A Z β)
    (l : Large p c η M σ α A Z β)
    (small : (γ-2*η)*p ≤ D) (dim : (D:ℝ)+K ≤ (γ+δ)*p) :
    ∃ T q m : ℕ, Lengths D K T q m p γ δ η M σ := by
  let q := ⌊ρ*p⌋₊
  let T := D-5*q
  let m := ⌊20*η*p⌋₊
  have pp : 0 < p := by linarith [l.base]
  have dp := mul_pos h.defect pp
  have ep := l.budget
  have rp : δ*p+10000*(η*p) = ρ*p := by
    linarith only [congrArg (fun x : ℝ => x*p) h.density]
  have gp : 8*(ρ*p) = γ*p := by
    linarith only [congrArg (fun x : ℝ => x*p) h.ratio]
  have mp : M*p = γ*p+δ*p+η*p+p := by
    linarith only [congrArg (fun x : ℝ => x*p) h.bound]
  have k : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have qp : (q:ℝ) ≤ ρ*p := Nat.floor_le (by linarith only [dp,ep,rp])
  have ql : ρ*p < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have mu : (m:ℝ) ≤ 20*η*p := Nat.floor_le (by linarith only [ep])
  have ml : 20*η*p < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have q7 : 7*q ≤ D := by
    have hh : 7*(q:ℝ) ≤ D := by linarith only [small,qp,gp,rp,ep,dp]
    exact_mod_cast hh
  have stop : D = T+5*q := by unfold T; omega
  have t0 : (D:ℝ) = T + 5*(q:ℝ) := by exact_mod_cast stop
  have q0 : 1 ≤ q := by
    have e : 1 ≤ (q:ℝ) := by linarith only [ql,rp,ep,dp]
    exact_mod_cast e
  have width : (T:ℝ)+q ≤ M*p := by
    linarith only [t0,ql,dim,k,mp,gp,dp,ep,rp,pp]
  have cost : σ*((T:ℝ)+q) ≤ η*p := by
    refine le_trans (mul_le_mul_of_nonneg_left width h.small.le) ?_
    rw [←mul_assoc,h.unit]
  have am := mul_le_mul_of_nonneg_right l.ambient pp.le
  have time : Timing D T q (η*p) :=
    ⟨by omega,stop,q0,by linarith only [ql,dp,rp,ep],
      by linarith only [dim,k,gp,rp,ql,ep],by linarith only [ep]⟩
  have diff : ((D-q:ℕ):ℝ) = (D:ℝ) - q := Nat.cast_sub (by omega)
  refine ⟨T,q,m,?_,?_,q0,?_,time,?_,?_,?_,?_,?_,?_⟩
  · linarith only [dim,mp,pp,k,ep]
  · linarith only [dim,mp,pp,am,ep]
  · linarith only [ep,ql,rp]
  · linarith only [t0,ql,gp,ep,rp,dp]
  · linarith only [t0,cost,qp,ep,rp,gp,dp]
  · linarith only [ml,ep]
  · linarith only [diff,mu,dim,k,gp,rp,ep,mp,pp,dp,ql]
  · linarith only [diff,mu,dim,k,gp,rp,ep,ql]
  · linarith only [dim,ep]

end Incidence
