module

public import Incidence.Schedule

/-! # Choosing constants before the parameter goes to infinity
The tolerances and the exponents depend only on the two growth
constants and the proposed positive incidence density. -/

@[expose] public section
noncomputable section
namespace Incidence
open Filter

structure Tuning (γ δ c ρ η M σ u α A Z β : ℝ) : Prop where
  positive : 0 < c
  defect : 0 < δ
  slack : 0 < η
  density : δ + 10000*η = ρ
  ratio : 8*ρ = γ
  bound : M = γ+δ+η+1
  large : 0 < M
  small : 0 < σ
  unit : σ*M = η
  charge : 1 < u
  cost : M = (u-2)*(10*η)
  take : 0 < α
  fraction : 2*α ≤ 1
  weight : 2*α*u ≤ σ/8
  rank : 0 < A
  triangular : 2 ≤ A*(10*η)^2
  nonzero : 0 < Z
  pair : A ≤ α/4*Z
  keep : 0 < β
  cap : β ≤ 1
  retain : β ≤ α*c/2
  flag : 3*β*M < c*η/2

variable {γ δ c ρ η M σ u α A Z β p : ℝ}

theorem tuning (hd : 0 < δ) (hg : 8*δ < γ) (hc : 0 < c) :
    ∃ ρ η M σ u α A Z β, Tuning γ δ c ρ η M σ u α A Z β := by
  let ρ := γ/8
  let η := (ρ-δ)/10000
  let M := γ+δ+η+1
  have he : 0 < η := by unfold η ρ; linarith
  have hm : 0 < M := by unfold M; linarith
  let σ := η/M
  let u := 2+M/(10*η)
  have hs : 0 < σ := by unfold σ; positivity
  have hu : 1 < u := by unfold u; linarith [show 0 < M/(10*η) by positivity]
  have up : 0 < u := one_pos.trans hu
  let α := min (1/4) (σ/(16*u))
  let A := 1/η^2
  have ht : 0 < α := lt_min (by norm_num) (by positivity)
  have ha : 0 < A := by unfold A; positivity
  let Z := 4*A/α
  let β := min 1 (min (α*c/2) (c*η/(12*M)))
  have hb : 0 < β := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨ρ,η,M,σ,u,α,A,Z,β,hc,hd,he,?_,?_,rfl,hm,hs,div_mul_cancel₀ _ hm.ne',
    hu,?_,ht,?_,?_,ha,?_,?_,?_,hb,min_le_left _ _,(min_le_right _ _).trans
      (min_le_left _ _),?_⟩
  · unfold η
    ring
  · unfold ρ
    ring
  · unfold u
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  · have v : α ≤ 1/4 := min_le_left _ _
    linarith
  · have v : α ≤ σ/(16*u) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp v]
  · have v : A*(10*η)^2 = 100 := by unfold A; field_simp; ring
    linarith
  · unfold Z
    positivity
  · have e : α/4*Z = A := by unfold Z; field_simp
    exact e.ge
  · have v : β ≤ c*η/(12*M) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp v,mul_pos hc he]

structure Large (p c η M σ α A Z β : ℝ) : Prop where
  base : 4 ≤ p
  ambient : M ≤ p
  budget : 4 ≤ η*p
  density : 1 ≤ c*p
  keep : 1 ≤ β*p
  target : 4 ≤ α*p
  rare : M ≤ α*p
  rank : 2 ≤ A*p
  loss : Z*M ≤ σ/8*p
  small : M ≤ σ/2*c*p
  thin : M^2 ≤ η*c*p
  line : 2*M*Real.log 2 ≤ η*Real.log p
  flag : M*max (Real.log (1/β)) 0 ≤ η/4*Real.log p
  fixed : Real.log 12 ≤ σ/8*Real.log p

theorem Tuning.eventual (h : Tuning γ δ c ρ η M σ u α A Z β) :
    ∀ᶠ p in atTop, Large p c η M σ α A Z β := by
  have lin (x : ℝ) {y : ℝ} (pos : 0 < y) : ∀ᶠ p in atTop, x ≤ y*p := by
    exact (eventually_ge_atTop (x/y)).mono fun p h => by
      rw [mul_comm]; exact (div_le_iff₀ pos).mp h
  have logs (x : ℝ) {y : ℝ} (pos : 0 < y) :
      ∀ᶠ p in atTop, x ≤ y*Real.log p := Real.tendsto_log_atTop.eventually (lin x pos)
  have s := h.small
  have c0 := h.positive
  have e := h.slack
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop M,
    lin 4 e,lin 1 c0,lin 1 h.keep,lin 4 h.take,lin M h.take,lin 2 h.rank,
    lin (Z*M) (show 0 < σ/8 by positivity),lin M (show 0 < σ/2*c by positivity),
    lin (M^2) (mul_pos e c0),logs (2*M*Real.log 2) e,
    logs (M * max (Real.log (1/β)) 0) (show 0 < η/4 by positivity),
    logs (Real.log 12) (show 0 < σ/8 by positivity)]
    with p a b d f g i j k l m n o q r
  exact ⟨a,b,d,f,g,i,j,k,l,m,n,o,q,r⟩

end Incidence
