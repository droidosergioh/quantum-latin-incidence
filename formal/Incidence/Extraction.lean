module

public import Incidence.Rows

/-! # Extracting many marked entries of low rank, with a common support
The parameters are explicit. A strict inequality in the choice of h
allows direct averaging without discarding zero-weight coordinates first. -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Module Submodule Finset Balance
open scoped Classical InnerProductSpace

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] {v : ι → E} {U T S B : Finset ι}
    {A : Finset E} {a : E} {i : ι} {k : ℕ} {n h b : ℝ}

variable [FiniteDimensional ℂ E]

theorem retain_half (bb : Bound v S n) (np : 0 < n) (hp : 0 < h)
    (low : h * (rankOf v B:ℝ) ≤ rankOf (matrices v) S)
    (small : 2*n*(rankOf (matrices v) S:ℝ) < h * size S) :
    size S < 2*size (S.filter fun i => v i ∉ block v B) := by
  let W := block v B
  have g : h * r W ≤ rankOf (matrices v) S := low
  have sum : size (S.filter fun i => v i ∈ W) + size (S.filter fun i => v i ∉ W) =
      size S := by
    unfold size
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun i => v i ∈ W)
  have f : 2*n*r W < size S := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ 2*n by positivity)]
  change size S < 2*size (S.filter fun i => v i ∉ W)
  linarith [bb.flat W]

theorem initial_cells (ref : Reference A) (bb : Bound v S n) (np : 0 < n)
    (hp : 0 < h) (kp : 0 < k) (sub : U ⊆ S)
    (large : size S < 2*size U)
    (small : 2*n*(rankOf (matrices v) S:ℝ) < h * size S)
    (cap : ∀ i ∈ S, (supp v A i).card ≤ k) :
    ∃ T ⊆ U, n ≤ size T * (k*h) ∧ (rankOf v T:ℝ) ≤ k*h := by
  have bu := bb.mono sub
  have pk : 0 < (k:ℝ) := by exact_mod_cast kp
  have threshold : n*(rankOf (matrices v) U:ℝ) < h*size U := by
    have m : (rankOf (matrices v) U:ℝ) ≤ rankOf (matrices v) S :=
      Nat.cast_le.mpr (rank_mono _ sub)
    linarith [mul_le_mul_of_nonneg_left m np.le,mul_lt_mul_of_pos_left large hp]
  have lt : (∑ a ∈ A, n * (rankOf v (cells v U a):ℝ)) <
      ∑ a ∈ A, k*h * massAt v U a := by
    rw [←mul_sum,←mul_sum,bu.total ref]
    have g := evaluated_rank v U A (k:=k) fun i hi => cap i (sub hi)
    linarith [mul_le_mul_of_nonneg_left g np.le,mul_lt_mul_of_pos_left threshold pk]
  obtain ⟨a,ha,good⟩ := exists_lt_of_sum_lt lt
  have mp : 0 < massAt v U a := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) good) (by positivity)
  have en := bu.cap (ref.unit a ha)
  have live := card_pos.mp (Nat.cast_pos.mp (mp.trans_le en))
  obtain ⟨i,hi⟩ := live
  have vp : v i ≠ 0 := norm_ne_zero_iff.mp (by rw [bu.unit _ (mem_filter.mp hi).1]; norm_num)
  have r1 : 1 ≤ (rankOf v (cells v U a):ℝ) := by exact_mod_cast rank_one hi vp
  refine ⟨cells v U a,filter_subset _ _,?_,?_⟩
  · have le := mul_le_mul_of_nonneg_left en (show 0 ≤ k*h by positivity)
    linarith [mul_le_mul_of_nonneg_left r1 np.le]
  · have le := mul_le_mul_of_nonneg_left (bu.bound a (ref.unit a ha))
      (show 0 ≤ k*h by positivity)
    exact le_of_mul_le_mul_left (by linarith) np

theorem marked (ref : Reference A) (bb : Bound v S n) (np : 0 < n)
    (hp : 0 < h) (kp : 0 < k) (kb : 2*(k:ℝ) ≤ b)
    (small : 2*n*(rankOf (matrices v) S:ℝ) < h * size S)
    (cap : ∀ i ∈ S, (supp v A i).card ≤ k) :
    ∃ V ⊆ S, V.Nonempty ∧ rankOf v V ≤ k ∧
        (∀ x ∈ V, ∀ y ∈ V, supp v A x = supp v A y) ∧
        Real.log n ≤ Real.log (size V) + loss k b h := by
  obtain ⟨B,_,low,rank⟩ := reducer v S h
  let U := S.filter fun i => v i ∉ block v B
  have us : U ⊆ S := filter_subset _ _
  have half : size S < 2*size U := retain_half bb np hp low small
  obtain ⟨T,ts,cost,dim⟩ := initial_cells ref bb np hp kp us half small cap
  have st := ts.trans us
  have rem : ∀ i ∈ T, v i ∉ block v B := fun i hi => (mem_filter.mp (ts hi)).2
  have k1 : 0 < (k:ℝ) := by exact_mod_cast kp
  have k2 : (k:ℝ) ≤ b := by linarith
  have tcap : ∀ i ∈ T, (supp v A i).card ≤ k := fun i hi => cap i (st hi)
  have p := peel_of_reducer st rem rank tcap (k1.trans_le k2) kb
  have mg := (Nat.cast_le (α:=ℝ)).mpr (rank_map (block v B).mkQ v T)
  obtain ⟨V,vt,live,uniform,lg⟩ := common (supp v A) n np kp hp k2 tcap cost
    (mg.trans dim) p
  have vs := vt.trans st
  exact ⟨V,vs,live,ref.bound live (fun i hi => cap i (vs hi)) uniform,uniform,lg⟩

end Incidence.Support
