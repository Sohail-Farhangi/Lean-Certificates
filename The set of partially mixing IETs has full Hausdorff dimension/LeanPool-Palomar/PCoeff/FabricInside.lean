module

public import PCoeff.FabricChart

/-! # Coordinates just inside the two rows -/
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


theorem inside (hu : u ∈ Ico 0 (B.w i)) : B.L i + u ∈ Ico 0 B.W :=
  B.into B.valid.1 (fun j ↦ (B.valid.2.2 j).1) ⟨(i,u),hu⟩

theorem right_inside (hu : u ∈ Ico 0 (B.w i)) : B.R i + u ∈ Ico 0 B.W :=
  B.into B.valid.2.1 (fun j ↦ (B.valid.2.2 j).2) ⟨(i,u),hu⟩

theorem near_left (hu : u ∈ Ico 0 (B.w i)) (ht : t ∈ Ioc 0 B.d)
    (hy : y ∈ Ico 0 (B.high i)) : B.L i + u - t ∈ Ico 0 B.W := by
  have hi : i ≠ B.a := by
    intro he
    rw [he,B.high_zero] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  exact ⟨sub_nonneg.mpr ((ht.2.trans (B.room.left _ hi)).trans (le_add_of_nonneg_right hu.1)),
    (sub_lt_self _ ht.1).trans (B.inside hu).2⟩

theorem near_right (hu : u ∈ Ico 0 (B.w i)) (ht : t ∈ Ioc 0 B.d)
    (hy : y ∈ Ico (B.high i) (B.r i)) : B.R i + u - t ∈ Ico 0 B.W := by
  have hi : i ≠ B.b := by
    intro he
    rw [he,B.r_eq,B.low_zero,sub_zero] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  exact ⟨sub_nonneg.mpr ((ht.2.trans (B.room.right _ hi)).trans (le_add_of_nonneg_right hu.1)),
    (sub_lt_self _ ht.1).trans (B.right_inside hu).2⟩

end Sheet

end Fabric

end PMix.Fixed
