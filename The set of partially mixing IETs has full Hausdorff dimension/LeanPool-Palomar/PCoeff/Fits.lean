module

public import PCoeff.Mixing

/-! # A rare-event control from the stationary hit frequency -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

variable {K κ s : ℝ} {e : ℕ → ℝ}

theorem Mixing.fits (M : Mixing μ W.letters K e)
    (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hz : ∀ i, μ.real (mark W 0 i) ≤ C*q)
    (hr : ∀ i : ℕ, |μ.real {x | W.hit x i} - κ*q| ≤ δ*q)
    (ha : ∀ i, μ.real (ambig W j i) ≤ s*q) :
    Control μ (mark W j) (C + K*C^2) q κ (e j*C + (δ+s)) (3*j) := by
  have hK := zero_le_one.trans M.pos
  have hz' : ∀ i, μ.real (mark W j i) ≤ C*q :=
    fun i ↦ (measureReal_mono (mark_zero W i j)).trans (hz i)
  refine ⟨fun i ↦ M.meas (cyl_mark W i j),fun i ↦ (hz' i).trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq
  · exact fun i l h ↦ (M.double hz j i l h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg _))
  · intro i
    let U := avoid (mark W j) (i-3*j)
    have h₁ := (M.close i j).trans (mul_le_mul_of_nonneg_left (hz' i) (M.nonneg _))
    have h₂ : |μ.real U * (μ.real (mark W j i) - κ*q)| ≤ (δ+s)*q := by
      rw [abs_mul,abs_of_nonneg measureReal_nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (real_one μ U)).trans (marked_rate hr ha i)
    rw [add_mul,mul_assoc]
    refine le_trans ?_ (add_le_add h₁ h₂)
    refine le_trans ?_ (abs_add_le _ _)
    dsimp [U]
    apply le_of_eq
    ring_nf

end Rare
end PMix.Fixed
