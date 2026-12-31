module

public import PCoeff.FabricTurn

/-! # The corner permutation is independent of the side lengths -/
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


theorem rotate (hi : i ≠ B.b) (hs : s ∈ Ioc 0 B.d) (ht : t ∈ Ioc 0 B.d)
    (hu : u ∈ Ico 0 s) (hv : v ∈ Ico 0 t) :
    B.turnAt s t (B.knot (B.other i) u v) = B.knot (B.left i) u v := by
  have hi' : B.other i ≠ B.b := fun h ↦ hi (B.other.injective (h.trans B.other_last.symm))
  have hj : B.left i ≠ B.a := fun h ↦ hi (B.left.injective (h.trans B.left_end.symm))
  have hd : B.d ≤ 4*B.g := by linarith only [B.room.small,B.room.good]
  have hh : B.H.move (-s) (B.knot (B.other i) u v) =
      B.put (B.R (B.other i) - (s-u)) (B.low (B.other i)+v) :=
    B.floor.upper _ (B.room.wide _) (hd.trans (B.room.deep _ hi')) hs hu
      ⟨hv.1,hv.2.trans_le ht.2⟩
  have hl : B.H.move (-s) (B.knot (B.left i) u (v-t)) =
      B.put (B.L (B.left i)-(s-u)) (B.high (B.left i)+(v-t)) :=
    B.floor.lower _ (B.room.wide _) (hd.trans (B.room.high _ hj).1) hs hu
      ⟨by linarith only [hv.1,ht.2],sub_neg.mpr hv.2⟩
  have hu' : s-u ∈ Ioc 0 B.d :=
    ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans hs.2⟩
  have he : B.extent i + (B.low (B.other i)+v + -t) =
      B.high (B.left i) + (v-t) := by rw [B.whole]; ring
  rw [B.step hi,← he,B.right_bottom hi hu'] at hl
  simp only [turnAt,Equiv.trans_apply]
  rw [hh,B.up,← hl,← B.H.add,neg_add_cancel,B.H.zero,knot,B.up,add_assoc,sub_add_cancel]
  rfl

end Sheet

end Fabric

end PMix.Fixed
