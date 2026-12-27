module
public import Revision.XQSubtract

/-! Change of origin at a highest-order polynomial. Its old slot is recycled for the new translate of zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

def swapTop (b : Pol) (v : Badge) :=
  if v = label b then (v.1, -b.leadingCoeff) else transport b v

theorem swap_first (b : Pol) (v : Badge) : (swapTop b v).1 = v.1 := by
  unfold swapTop
  split
  · rfl
  exact transport_first _ _

theorem swap_size (b : Pol) (N : Multiset Badge) :
    weightOf (N.map (swapTop b)) = weightOf N := by
  simp [weightOf,Multiset.map_map,swap_first]

theorem moved_low {p : Pol} (h : p.natDegree < b.natDegree) :
    label (p-b) = swapTop b (label b) := by
  simp only [swapTop,↓reduceIte,label,natDegree_sub_eq_right_of_natDegree_lt h,
    leadingCoeff,coeff_sub,coeff_eq_zero_of_natDegree_lt h,zero_sub]

theorem moved_top {p : Pol} (h : p.natDegree = b.natDegree)
    (he : b.natDegree ≤ (p-b).natDegree) (hn : p-b ≠ 0) :
    label (p-b) = swapTop b (label p) := by
  rw [swapTop,ite_eq_right (distinct_label h.ge he hn),subtract_label h.ge he]


end Katznelson.Progression
end
