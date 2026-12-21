module

public import Incidence.Spread
public import Incidence.Window

/-! # A quantitative light direction lemma
The two exceptional sets are costly pivots for the conditional
law on the lightest atoms, and pivots with many unmarked partners.
Only numerical bounds, the subspace mass and the cuts are assumed. -/

@[expose] public section
noncomputable section
namespace Incidence
open Finset Submodule Module Labels
open scoped Classical

structure Costs (D l m : ℕ) (p N σ t h a u : ℝ) : Prop where
  target : 0 < t
  cap : 2*t ≤ N
  bad : 0 < h
  slope : 0 ≤ a
  unit : 0 ≤ u
  small : p^(l+m+2) ≤ t/4
  rare : p^(l+m+2)*Real.log N ≤ t * Real.log p
  cost : Real.log N / Real.log p + m < (m:ℝ) * u
  rank : (2:ℝ)^D * (⌈p⌉₊:ℝ)^(l+m) ≤ a * (N/2)
  triangular : 2 ≤ a * ((m:ℝ)*(m+1))
  pairs : a*N^2 ≤ t/4 * h
  loss : 2*t*u*Real.log p + N * Real.log 12 + h * Real.log N ≤ σ/2*(N * Real.log p)

variable {E Y : Type*} [AddCommGroup E] [Module ℂ E] {A B C : Finset E}
    {R : Space E} {I J : Finset (Space E)} {w : Space E → ℝ}
    {l m D : ℕ} {p a t h u σ N : ℝ}

omit [AddCommGroup E] [Module ℂ E] in
theorem scarce {f : E → ℝ} (pos : 0 < h) (nonneg : ∀ i ∈ A, 0 ≤ f i)
    (bound : ∑ i ∈ A, f i ≤ t*h) : size (A.filter fun i => h < f i) ≤ t := by
  let S := A.filter fun i => h < f i
  have cmp : ∑ _i ∈ S, h ≤ ∑ i ∈ S, f i :=
    sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul] at cmp
  exact le_of_mul_le_mul_right (cmp.trans ((sum_le_sum_of_subset_of_nonneg
    (show S ⊆ A from filter_subset _ _) fun i hi _ => nonneg i hi).trans bound)) pos

theorem Costs.mono (hp : 1 < p) (c : Costs D l m p N σ t h a u)
    {k : ℕ} (le : k ≤ l) (log : 0 ≤ Real.log N) :
    Costs D k m p N σ t h a u := by
  have cmp := pow_le_pow_right₀ hp.le (show k+m+2 ≤ l+m+2 by omega)
  have hc : (1:ℝ) ≤ ⌈p⌉₊ := hp.le.trans (Nat.le_ceil p)
  exact ⟨c.target,c.cap,c.bad,c.slope,c.unit,cmp.trans c.small,
    (mul_le_mul_of_nonneg_right cmp log).trans c.rare,c.cost,
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc
      (show k+m ≤ l+m by omega)) (by positivity)).trans c.rank,
    c.triangular,c.pairs,c.loss⟩

theorem Costs.transfer (hp : 1 < p) (c : Costs D l m p (size A) σ t h a u)
    (k : A.Nonempty) (take : t ≤ size B) (cap : size B ≤ 2*t)
    {x : E} (low : entropy p B R - entropy p B (ray R x) ≤ u)
    (flags : Info.raw A (ray R) - Info.raw A (ray (ray R x)) ≤
      Info.raw B (ray R) - Info.raw B (ray (ray R x)) +
      size A * Real.log 12 + size C * Real.log (size A)) (few : size C ≤ h) :
    entropy p A R - entropy p A (ray R x) ≤ σ/2 := by
  have ln := Real.log_pos hp
  have s : 0 < size B := c.target.trans_le take
  unfold entropy Info.H at *
  rw [←sub_div,div_le_iff₀ (mul_pos s ln)] at low
  rw [←sub_div,div_le_iff₀ (Info.normalizer hp k)]
  have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap c.unit) ln.le
  linarith [c.loss,mul_le_mul_of_nonneg_right few (log_size_nonneg A)]

variable [FiniteDimensional ℂ E]

theorem Mass.cell (mass : Mass p A) (hp : 1 < p) (n : (finrank ℂ E:ℝ) ≤ p^2)
    (S : Space E) (le : d S ≤ l) :
    size (inside A S) ≤ p^(l+2) := by
  have dim : r S ≤ p^2 := (Nat.cast_le.mpr (finrank_le _)).trans n
  have exp := pow_le_pow_right₀ hp.le (show d S-1 ≤ l by omega)
  rw [add_comm,pow_add]
  exact (mass S).trans (mul_le_mul dim exp (pow_nonneg (one_pos.trans hp).le _) (sq_nonneg _))

theorem small_cost (hp : 1 < p) (c : Costs D (d R) m p (size A) σ t h a u)
    (sub : B ⊆ A) (take : t ≤ size B)
    (room : ∀ S : Space E, d S ≤ d R+m → size (inside A S) ≤ p^(d R+m+2))
    :
    size (costly p B B R u) ≤ t/4 := by
  have s : B.Nonempty := card_pos.mp (Nat.cast_pos.mp (c.target.trans_le take))
  have ln := Real.log_pos hp
  have cmp := Real.log_le_log (size_pos s) (size_mono sub)
  have cost : entropy p B R ≤ Real.log (size A)/Real.log p :=
    (Info.H_bounded hp _ s).trans (div_le_div_of_nonneg_right cmp ln.le)
  by_contra! h
  have t1 := projected_cost (m := m) (e := 1) hp (A := B) (X := B)
    (R := R) (a := u) (b := t/4) (by
      intro S _ hs
      have count := (size_mono (inside_mono sub S)).trans (room S hs)
      refine ⟨count.trans c.small,?_⟩
      rw [errorAt,div_le_iff₀ (Info.normalizer hp s),one_mul]
      exact (mul_le_mul count cmp (log_size_nonneg _) (by positivity)).trans
        (c.rare.trans (mul_le_mul_of_nonneg_right take ln.le))) h
  linarith [c.cost]

theorem light_pivots (hp : 1 < p) (n : (finrank ℂ E:ℝ) ≤ p^2)
    (mass : Mass p A) (cuts : Cuts ⌈p⌉₊ A)
    (c : Costs (finrank ℂ E) (d R) m p (size A) σ t h a u) :
    t/2 ≤ size (A.filter fun x => x ∉ R ∧
      entropy p A R - entropy p A (ray R x) ≤ σ/2) := by
  let F := pts A R
  let M := size (pre A (ray R) F)
  have take := c.target
  have cap := c.cap
  have non : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (show 0 < size A by linarith))
  have z : size (inside A R) ≤ t/4 :=
    (mass.cell hp n _ (show d R ≤ d R+m by omega)).trans c.small
  have many : size A/2 ≤ M := by unfold M F; linarith [pre_size A R]
  have pos : 0 < M := by linarith
  have atom (i : Space E) (hi : i ∈ F) : count A (ray R) i ≤ t := by
    obtain ⟨x,_,rfl⟩ := (mem_pts.mp hi).2
    exact (mass.count hp n R x).trans ((pow_le_pow_right₀ hp.le
      (show d R+2 ≤ d R+m+2 by omega)).trans (c.small.trans (by linarith)))
  obtain ⟨I,J,cover,dis,ip,ic,ord⟩ := Labels.split take.le pos
    (show t ≤ size (pre A (ray R) F) by change t ≤ M; linarith) atom
  have hc : 1 < ⌈p⌉₊ := by
    have e : (1:ℝ) < ⌈p⌉₊ := hp.trans_le (Nat.le_ceil p)
    exact_mod_cast e
  have sp := square_spread hc cuts c.slope (R := R) (show M = _ from rfl) pos
    (c.rank.trans (mul_le_mul_of_nonneg_left many c.slope)) c.triangular
  have cnt := marked_bound c.slope (show M = size (pre A (ray R) F) from rfl)
    pos sp cover dis ord
  have bigger : M ≤ size A := size_mono (pre_sub _ _ _)
  let w := weight A (ray R) M
  let B := pre A (ray R) I
  let C := costly p B B R u
  let Z := B.filter fun x => h < size (miss A R I J w x)
  let G := A.filter fun x => x ∉ R ∧ entropy p A R - entropy p A (ray R x) ≤ σ/2
  have combined : ∑ x ∈ B, size (miss A R I J w x) ≤ t/4*h :=
    cnt.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le bigger 2) c.slope).trans c.pairs)
  have zs : size Z ≤ t/4 := scarce c.bad (fun _ _ => Nat.cast_nonneg _) combined
  have cs : size C ≤ t/4 := small_cost hp c (pre_sub _ _ _) ip (mass.cell hp n)
  have sub : B ⊆ G ∪ (Z ∪ C) := by
    intro x hx
    by_cases inZ : x ∈ Z
    · exact mem_union_right _ (mem_union_left _ inZ)
    by_cases inC : x ∈ C
    · exact mem_union_right _ (mem_union_right _ inC)
    have parts := not_or.mp (show ¬(x ∈ R ∨ u < entropy p B R - entropy p B (ray R x)) from
      fun t => inC (mem_filter.mpr ⟨hx,t⟩))
    have few : size (miss A R I J w x) ≤ h := le_of_not_gt fun t => inZ (mem_filter.mpr ⟨hx,t⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨pre_sub _ _ _ hx,parts.1,c.transfer hp non ip ic
      (le_of_not_gt parts.2) (conditional_loss cover w x) few⟩)
  have total : size B ≤ size G + (size Z + size C) := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  change t/2 ≤ size G
  change t ≤ size B at ip
  linarith

end Incidence
