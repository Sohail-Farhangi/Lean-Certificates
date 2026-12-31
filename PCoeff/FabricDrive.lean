module

public import PCoeff.FabricMesh
public import PCoeff.DefectDrive

/-! # A corner translation realized by three allowed motions -/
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

open PMix.Sectors.Motion Defect
variable {s v : ℝ}


def drive (i j : Fin k) : Equiv.Perm B.Points :=
  ((B.V.move (-(3*B.g))).trans (B.H.move (spanGap B.row i j B.w))).trans
    (B.V.move (3*B.g + spanGap B.row i j B.z))

theorem drive_act (i j : Fin k) : Acts B.action (B.drive i j) := by
  have h : 3*B.g ∈ B.field := B.field.mul_mem (by simp) B.kg
  have hx : spanGap B.row i j B.w ∈ B.field := B.field.sub_mem (B.kL j) (B.kL i)
  have hz : spanGap B.row i j B.z ∈ B.field := B.field.sub_mem (B.khigh j) (B.khigh i)
  exact ((B.north.act ⟨_,B.field.neg_mem h⟩).trans
    (B.east.act ⟨_,hx⟩) B.shifts).trans (B.north.act ⟨_,B.field.add_mem h hz⟩) B.shifts

theorem drive_on (D : Lane B.m B.w B.z B.d B.g i j) (hi : i ≠ B.b)
    (p : Corner B.radius) :
    B.drive i j (B.knot i p.1.val p.2.val) = B.knot j p.1.val p.2.val := by
  have hh := B.room.move_lane B.floor D hi p.1.property p.2.property
  have h₁ (x : Fin k → ℝ) (s : ℝ) :
      Zip.L B.row x i + s + spanGap B.row i j x = Zip.L B.row x j + s := by
    unfold spanGap; ring
  rw [h₁,h₁] at hh
  exact hh

end Sheet

end Fabric

end PMix.Fixed
