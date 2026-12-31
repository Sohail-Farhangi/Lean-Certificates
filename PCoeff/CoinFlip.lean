module

public import PMix.MaximumMinor
public import PCoeff.AbsoluteWide

/-! # Transposition leaves the second-size statistic unchanged -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {ι : Type*} {k : ℕ} {A : ι → Square k} {J J' M N : Square k} {δ ε t : ℝ}


theorem size_flip (M : Square k) : size Mᵀ = size M := by
  simp only [size,total,Matrix.row_apply,Matrix.transpose_apply]
  exact sum_comm

theorem minors_flip [NeZero k] (M : Square k) : ‖minors Mᵀ‖ ≤ ‖minors M‖ := by
  obtain ⟨i,j,a,b,h⟩ := minor_max Mᵀ
  rw [← h]
  exact minor_le M a b i j

theorem second_flip [NeZero k] (M : Square k) : second Mᵀ = second M := by
  have h := minors_flip Mᵀ
  rw [Matrix.transpose_transpose] at h
  rw [second,second,size_flip,le_antisymm (minors_flip M) h]

end Coin

end PMix.Fixed
