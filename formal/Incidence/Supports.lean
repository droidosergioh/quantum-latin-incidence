module

public import Incidence.Stages

/-! # Counting the support patterns in a short list of coordinates -/

@[expose] public section
noncomputable section
namespace Incidence.Support
open Finset
open scoped Classical

variable {ι J : Type*} {T U : Finset ι} {m d : Finset ι → ℕ}
    {h B : ℝ} {k : ℕ}

theorem large_fibre [DecidableEq J] (f : ι → J) (live : U.Nonempty) :
    ∃ V ⊆ U, V.Nonempty ∧ (∀ x ∈ V, ∀ y ∈ V, f x = f y) ∧
        Real.log (size U) ≤ Real.log (size V) + Real.log (size (U.image f)) := by
  let A := U.image f
  let part := fun j => U.filter fun i => f i = j
  obtain ⟨j,hj,big⟩ := exists_max_image A (fun x => size (part x)) (live.image f)
  have vn : (part j).Nonempty := filter_nonempty_iff.mpr (mem_image.mp hj)
  refine ⟨part j,filter_subset _ _,vn,fun x hx y hy => (mem_filter.mp hx).2.trans
    (mem_filter.mp hy).2.symm,?_⟩
  have g : (∑ i ∈ A, size (part i)) = size U := by
    have r := sum_fiberwise_of_maps_to (s:=U) (t:=A) (g:=f)
      (fun x h => mem_image_of_mem _ h) (fun _ => (1:ℝ))
    simpa [size,part] using r
  have le : size U ≤ size A * size (part j) := by
    rw [←g]
    simpa [size] using sum_le_card_nsmul A (fun i => size (part i)) _ big
  have out := Real.log_le_log (size_pos live) le
  rwa [Real.log_mul (size_pos (live.image f)).ne' (size_pos vn).ne',add_comm] at out

def patterns (k : ℕ) (B : ℝ) := k*(1+Real.log (B/k))

theorem patterns_bound (f : ι → Finset J) (live : U.Nonempty) (pos : 0 < k)
    (kb : (k:ℝ) ≤ B) (cover : size (U.biUnion f) ≤ B)
    (cap : ∀ i ∈ U, (f i).card ≤ k) :
    Real.log (size (U.image f)) ≤ patterns k B := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast pos
  have bp := kp.trans_le kb
  let z : ℝ := k/B
  have zp : 0 < z := by unfold z; positivity
  have z1 : z ≤ 1 := (div_le_one bp).mpr kb
  let A := U.biUnion f
  let Y := U.image f
  have sub : Y ⊆ A.powerset := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_powerset.mpr (fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩)
  have bound : size Y * z^k ≤ (1+z)^A.card := by
    calc
      size Y * z^k = ∑ _w ∈ Y, z^k := by simp [size]
      _ ≤ ∑ w ∈ Y, z^w.card := by
        refine sum_le_sum fun w hw => pow_le_pow_of_le_one zp.le z1 ?_
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
        exact cap _ hx
      _ ≤ ∑ w ∈ A.powerset, z^w.card :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by simpa using (prod_one_add (f:=fun _ => z) A).symm
  have yp : 0 < size Y := size_pos (live.image f)
  have lg := Real.log_le_log (mul_pos yp (pow_pos zp _)) bound
  rw [Real.log_mul yp.ne' (pow_pos zp _).ne',Real.log_pow,Real.log_pow] at lg
  have g : (A.card:ℝ)*Real.log (1+z) ≤ k := by
    calc
      _ ≤ (A.card:ℝ)*z := mul_le_mul_of_nonneg_left (by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1+z by positivity)]) (by positivity)
      _ ≤ B*z := mul_le_mul_of_nonneg_right cover zp.le
      _ = k := mul_div_cancel₀ _ bp.ne'
  have e : Real.log z = -Real.log (B/k) := by
    rw [← Real.log_inv,inv_div]
  rw [e] at lg
  change Real.log (size Y) ≤ _
  unfold patterns
  linarith

def loss (k : ℕ) (B h : ℝ) :=
  Real.log (k*h) + stages (k*h) * stageCost (k/B) h (k*h) + patterns k B

theorem common (f : ι → Finset J) (n : ℝ) (hn : 0 < n) (pos : 0 < k)
    (hh : 0 < h) (kb : (k:ℝ) ≤ B)
    (cap : ∀ i ∈ T, (f i).card ≤ k) (start : n ≤ size T * (k*h))
    (rank : (m T:ℝ) ≤ k*h)
    (p : Peel T m d (fun U => size (U.biUnion f) ≤ B) (k/B) h) :
    ∃ V ⊆ T, V.Nonempty ∧ (∀ x ∈ V, ∀ y ∈ V, f x = f y) ∧
        Real.log n ≤ Real.log (size V) + loss k B h := by
  have live : T.Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht] at start
    simp [size] at start
    linarith
  obtain ⟨U,sub,un,cover,lb⟩ := p.finish live hh.le rank
  obtain ⟨V,vu,vn,const,card⟩ := large_fibre f un
  have c := patterns_bound f un pos kb cover fun i hi => cap i (sub hi)
  have t := Real.log_le_log hn start
  rw [Real.log_mul (size_pos live).ne' (by positivity)] at t
  refine ⟨V,vu.trans sub,vn,const,t.trans ?_⟩
  have f' := card.trans (add_le_add (le_refl _) c)
  refine le_trans (add_le_add (lb.trans (add_le_add f' (le_refl _))) (le_refl _)) ?_
  unfold loss
  exact le_of_eq (by ring)

end Incidence.Support
