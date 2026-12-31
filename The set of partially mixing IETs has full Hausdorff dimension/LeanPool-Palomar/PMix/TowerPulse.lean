module

public import PMix.TowerPhase
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # A finite Hilbert-space pulse estimate

On a tower of height h take the first h mutually orthogonal translates
of its bottom pulse. Align them with an eigenvector, or with one frequency
in a short interval. The full energy is exactly h times the pulse energy.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace PMix.Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : ℕ → H ≃ₗᵢ[ℂ] H} {x e : H} {h : ℕ} {ω : ℝ}

def OrthogonalPulse (U : ℕ → H ≃ₗᵢ[ℂ] H) (x : H) (h : ℕ) : Prop :=
  ∀ i ∈ range h, ∀ j ∈ range h, j ≠ i → ⟪U i x, U j x⟫_ℂ = 0

def aligned (U : ℕ → H ≃ₗᵢ[ℂ] H) (x : H) (h : ℕ) (ω : ℝ) : H :=
  ∑ i ∈ range h, phase (-(ω * i)) • U i x

theorem OrthogonalPulse.energy (hp : OrthogonalPulse U x h) (ω : ℝ) :
    ‖aligned U x h ω‖^2 = (h:ℝ) * ‖x‖^2 := by
  let v := fun i : ℕ ↦ phase (-(ω * i)) • U i x
  have hs : ⟪∑ i ∈ range h, v i, ∑ j ∈ range h, v j⟫_ℂ =
      ∑ _i ∈ range h, (‖x‖ : ℂ)^2 := by
    rw [sum_inner]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, sum_eq_single_of_mem i hi]
    · rw [inner_self_eq_norm_sq_to_K]
      simp [v,norm_smul]
    intro j hj hne
    simp only [v,inner_smul_left,inner_smul_right,hp i hi j hj hne,mul_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  unfold aligned
  rw [hs, sum_const, card_range, nsmul_eq_mul]
  norm_cast

def EigenAt (U : ℕ → H ≃ₗᵢ[ℂ] H) (ω : ℝ) (e : H) : Prop :=
  ∀ i, U i e = phase (ω * i) • e

theorem EigenAt.coeff (he : EigenAt U ω e) (x : H) (n : ℕ) :
    ⟪e, U n x⟫_ℂ = phase (ω*n) * ⟪e,x⟫_ℂ := by
  have h := (U n).inner_map_map e x
  rw [he n,inner_smul_left] at h
  rw [← h,← mul_assoc]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem EigenAt.aligned_coeff (he : EigenAt U ω e) (x : H) (h : ℕ) :
    ⟪e,aligned U x h ω⟫_ℂ = (h : ℂ) * ⟪e,x⟫_ℂ := by
  rw [aligned,inner_sum]
  simp only [inner_smul_right,he.coeff,← mul_assoc, ← phase_add,neg_add_cancel,phase_zero,
    one_mul,sum_const,card_range,nsmul_eq_mul]

theorem EigenAt.pulse (he : EigenAt U ω e) (hp : OrthogonalPulse U x h)
    (hb : (h:ℝ) * ‖x‖^2 ≤ 1) : (h:ℝ) * ‖⟪e,x⟫_ℂ‖ ≤ ‖e‖ := by
  have hn : ‖aligned U x h ω‖ ≤ 1 := by
    nlinarith only [hp.energy ω,hb]
  have hu := (norm_inner_le_norm e (aligned U x h ω) (𝕜 := ℂ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)
  rwa [he.aligned_coeff, norm_mul,Complex.norm_natCast] at hu

end PMix.Tower
