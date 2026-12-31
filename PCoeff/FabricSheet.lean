module

public import PCoeff.FabricCycles

/-! # A standard suspension with horizontal and vertical room -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}


structure Sheet (k : ℕ) where
  row : Rows (Fin k)
  m : Order.Marks row
  w : Fin k → ℝ
  z : Fin k → ℝ
  d : ℝ
  g : ℝ
  room : Defect.Room m w z d g
  left : Equiv.Perm (Fin k)
  right : Equiv.Perm (Fin k)
  fl : Cyclic row.top m.a m.b left
  fr : Cyclic row.bottom m.b m.a right

theorem Sheet.exists_of_room {m : Order.Marks p} (h : Defect.Room m x z d g) :
    ∃ B : Sheet k, B.row = p ∧ B.w = x ∧ B.z = z ∧ B.d = d ∧ B.g = g := by
  have hv := m.axis.1
  have hl := hv.1
  have hr := hv.2.1
  have h₁ (i) := (hv.2.2 i).1
  have h₂ (i) := (hv.2.2 i).2
  rw [m.axis.2.2.1] at hl
  rw [m.axis.2.2.2] at hr
  obtain ⟨l,hl'⟩ := cyclic_exists hl (fun i ↦ by rw [List.cons_append,← m.axis.2.2.1]; exact h₁ i)
  obtain ⟨r,hr'⟩ := cyclic_exists hr (fun i ↦ by rw [List.cons_append,← m.axis.2.2.2]; exact h₂ i)
  rw [List.cons_append,← m.axis.2.2.1] at hl'
  rw [List.cons_append,← m.axis.2.2.2] at hr'
  exact ⟨⟨p,m,x,z,d,g,h,l,r,hl',hr'⟩,rfl,rfl,rfl,rfl,rfl⟩

namespace Sheet
variable (B : Sheet k)

abbrev L := PMix.Zip.L B.row B.w
abbrev R := PMix.Zip.R B.row B.w
abbrev r := roof B.row B.z
abbrev W := ∑ i, B.w i
abbrev high := PMix.Zip.L B.row B.z
abbrev low := PMix.Zip.R B.row B.z
abbrev a := B.m.a
abbrev b := B.m.b

theorem neq : B.a ≠ B.b := B.m.axis.2.1
theorem valid : B.row.Valid := B.m.axis.1
theorem pos (i) : 0 < B.w i := B.room.pos.trans_le (B.room.wide i)
theorem large (i) : B.d ≤ B.r i :=
  le_trans (by linarith only [B.room.good,B.room.small]) (B.room.tall i)
theorem live (i) : 0 < B.r i := B.room.pos.trans_le (B.large _)

end Sheet

end Fabric

end PMix.Fixed
