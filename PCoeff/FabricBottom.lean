module

public import PCoeff.FabricTop

/-! # Crossing a lower flag, including a double end column -/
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


theorem west_bottom (i : Fin k) (hy : y ∈ Ico (B.low i) 0) :
    West B.H B.put B.d (B.R i) y := by
  intro u hu
  obtain ⟨j,rfl⟩ := B.other.surjective i
  have hj : j ≠ B.b := by
    intro he
    rw [he,B.other_last,B.low_zero] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  have hm : B.high (B.left j) ≤ B.extent j + y := by
    rw [B.whole]
    linarith only [hy.1]
  let q : Strip B.extent :=
    ⟨(j,B.extent j+y),(B.above _).trans hm,add_lt_of_neg_right _ hy.2⟩
  have he : (B.pattern.weave q).val = (B.other j,B.r (B.other j)+y) := by
    change weaveRaw B.left B.other B.high B.r B.extent (j,B.extent j+y) = _
    simp [weaveRaw,not_lt.mpr hm,add_comm y]
  have hh := B.westward q hu
  rw [B.start,he] at hh
  change B.H.move (-u) (B.put (B.L (B.other j)) (B.r (B.other j)+y)) =
    B.put (B.L j+B.w j-u) (B.extent j+y) at hh
  have ho := B.over (i:=B.other j) (x:=0) ⟨le_rfl,B.pos _⟩ y
  rw [add_zero,add_zero] at ho
  rwa [ho,B.right_bottom hj hu] at hh

end Sheet

end Fabric

end PMix.Fixed
