module

public import Incidence.Tight

/-! # A second moment for mixtures of subspace projections -/

@[expose] public section
noncomputable section
namespace Incidence.Groups
open Filter Finset Module Submodule Support Balance
open scoped Classical InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S A B X Y U V G : Finset E} {W R : Space E} {x y : E}
    {γ σ δ ε θ c p n C b a h η : ℝ}
variable {P : Finset (Finset E)}

variable {J : Type*}

def mixture (D : Finset J) (V : J → Space E) (z : J → ℝ) (x : E) :=
  ∑ i ∈ D, (z i : ℂ) • (V i).starProjection x

theorem mixture_inner (D : Finset J) (V : J → Space E) (z : J → ℝ) (x : E) :
    ⟪mixture D V z x,x⟫_ℂ = ↑(∑ i ∈ D, z i * weight (V i) x) := by
  simp only [mixture,sum_inner,inner_smul_left,Complex.conj_ofReal,inner_projection,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem mixture_bound (D : Finset J) (V : J → Space E) (z : J → ℝ) (unit : ‖x‖ = 1) :
    (∑ i ∈ D, z i * weight (V i) x)^2 ≤ ‖mixture D V z x‖^2 := by
  have g := norm_inner_le_norm (𝕜:=ℂ) (mixture D V z x) x
  rw [mixture_inner,unit,mul_one,Complex.norm_real,Real.norm_eq_abs] at g
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) g 2

theorem mixture_total (D : Finset J) (V : J → Space E) (z : J → ℝ)
    (u : E) (W : Space E) :
    ⟪mixture D V z u,W.starProjection u⟫_ℂ =
    ∑ i ∈ D, (z i:ℂ) * ⟪(V i).starProjection u,W.starProjection u⟫_ℂ := by
  simp only [mixture,sum_inner,inner_smul_left,Complex.conj_ofReal]

theorem Tight.mixture_one (t : Tight S n) (D : Finset J) (V : J → Space E) (z : J → ℝ)
    (W : Space E) :
    ∑ s ∈ S, ⟪mixture D V z s,W.starProjection s⟫_ℂ =
      (n:ℂ) * ↑(∑ i ∈ D, z i * overlap W (V i)) := by
  simp_rw [mixture_total]
  rw [sum_comm]
  simp_rw [←mul_sum,t.mixed_sum]
  rw [Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul,overlap_symm]
  ring

theorem Tight.mixture_norm (t : Tight S n) (D : Finset J) (V : J → Space E) (z : J → ℝ) :
    ∑ s ∈ S, ‖mixture D V z s‖^2 =
      n * ∑ i ∈ D, z i * ∑ j ∈ D, z j * overlap (V i) (V j) := by
  apply Complex.ofReal_injective
  have g : ∀ s, (↑(‖mixture D V z s‖^2):ℂ) =
      ∑ i ∈ D, (z i:ℂ) * ⟪mixture D V z s,(V i).starProjection s⟫_ℂ := by
    intro s
    have e : (↑(‖mixture D V z s‖^2):ℂ) = ⟪mixture D V z s,mixture D V z s⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    rw [e]
    conv_lhs => rhs; rw [mixture]
    simp_rw [inner_sum,inner_smul_right]
  rw [Complex.ofReal_sum]
  simp_rw [g]
  rw [sum_comm]
  simp_rw [←mul_sum,t.mixture_one]
  rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul]
  ring

theorem Tight.second_moment (t : Tight S n) (D : Finset J) (V : J → Space E) (z : J → ℝ) :
    ∑ s ∈ S, (∑ i ∈ D, z i * weight (V i) s)^2 ≤
      n * ∑ i ∈ D, z i * ∑ j ∈ D, z j * overlap (V i) (V j) :=
  (sum_le_sum (fun s hs => mixture_bound D V z (t.unit s hs))).trans_eq
    (t.mixture_norm D V z)

end Incidence.Groups
