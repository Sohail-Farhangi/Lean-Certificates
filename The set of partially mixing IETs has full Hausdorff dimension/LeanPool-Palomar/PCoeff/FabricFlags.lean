module

public import PCoeff.FabricSheet

/-! # Endpoint data for the two cyclic successors -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem high_zero : B.high B.a = 0 := by simp [high,a,PMix.Zip.L,B.m.axis.2.2.1,position]
theorem low_zero : B.low B.b = 0 := by simp [low,b,PMix.Zip.R,B.m.axis.2.2.2,position]
theorem above (i) : 0 ≤ B.high i := by
  by_cases h : i = B.a
  · rw [h,B.high_zero]
  exact le_trans (by linarith only [B.room.good]) (B.room.high i h).1

theorem below (i) : B.low i ≤ 0 := by
  by_cases h : i = B.b
  · rw [h,B.low_zero]
  have ht : 4*B.g ≤ -B.low i := B.room.deep _ h
  linarith only [ht,B.room.good]

theorem left_end : B.left B.b = B.a := B.fl.1
theorem right_end : B.right B.a = B.b := B.fr.1
theorem r_eq (i) : B.r i = B.high i - B.low i := rfl
theorem step (hi : i ≠ B.b) : B.L (B.left i) = B.L i + B.w i := B.fl.2 i hi _
theorem step' (hi : i ≠ B.a) : B.R (B.right i) = B.R i + B.w i := B.fr.2 i hi _
theorem hs (hi : i ≠ B.b) : B.high (B.left i) = B.high i + B.z i := B.fl.2 i hi _
theorem ls (hi : i ≠ B.a) : B.low (B.right i) = B.low i + B.z i := B.fr.2 i hi _

end Sheet

end Fabric

end PMix.Fixed
