module

public import PCoeff.FabricEnds
public import PCoeff.FabricStack
public import PCoeff.FabricRegroup

/-! # The seam length identities for arbitrary standard pairs -/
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


def other : Equiv.Perm (Fin k) := (Equiv.swap B.a B.b).trans B.right

abbrev extent := stackHeight B.a B.b B.r

theorem other_first : B.other B.a = B.right B.b := by simp [other]

theorem other_last : B.other B.b = B.b := by simp [other,B.right_end]

theorem other_mid (hi : i ≠ B.a) (hi' : i ≠ B.b) : B.other i = B.right i := by
  simp [other,Equiv.swap_apply_of_ne_of_ne hi hi']

theorem whole (i : Fin k) : B.extent i = B.high (B.left i) - B.low (B.other i) := by
  by_cases hb : i = B.b
  · subst i; simp [extent,stackHeight,B.left_end,B.other_last,B.high_zero,B.low_zero]
  by_cases ha : i = B.a
  · subst i
    have he : B.high B.b + B.z B.b = B.low B.a + B.z B.a :=
      (B.top_sum B.z).trans (B.bottom_sum B.z).symm
    rw [extent,stackHeight,ite_eq_right hb,ite_eq_left rfl,B.hs hb,B.other_first,B.ls B.neq.symm,
      B.r_eq,B.r_eq]
    linarith
  rw [extent,stackHeight,ite_eq_right hb,ite_eq_right ha,B.hs hb,B.other_mid ha hb,B.ls ha,
    B.r_eq]
  ring

theorem pattern : Split B.left B.other B.high B.r B.extent := by
  refine ⟨B.above,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [B.r_eq]; linarith only [B.below i]
  rw [B.whole,B.r_eq]
  ring

end Sheet

end Fabric

end PMix.Fixed
