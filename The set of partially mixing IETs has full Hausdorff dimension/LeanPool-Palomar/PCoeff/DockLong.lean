module

public import PCoeff.DockPort

/-! # Strictly positive return lengths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


theorem left_ne (C : Return.Cut r A J) : A ≠ [] := by
  have hk := C.rank
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  intro ha
  have hh := C.lp i j
  simp [ha,product,h] at hh

theorem span_pos (C : Return.Cut r A J) (g : Gaps r A J) :
    0 < (Rauzy.segment A J g.val).length := by
  have h := List.length_pos_iff.mpr (left_ne C)
  simp only [Rauzy.segment,List.length_append]
  omega

theorem segment_start (C : Return.Cut r A J) (g : Gaps r A J)
    (hx : x ∈ raw (Rauzy.segment A J g.val ++ J)) :
    x ∈ raw J := by
  apply Walk.raw_prefix ((g.property.1.append C.left).append C.right)
  simpa only [Rauzy.segment,List.append_assoc] using hx

end Dock
end PMix.Fixed
