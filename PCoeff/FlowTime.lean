module

public import PCoeff.FlowBarrier
public import PCoeff.DefectRecenter

/-! # A linear time bound below the shortest return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap PMix.Fixed.Clock

variable {f : Fin k → ℝ}


theorem short_time (X : Spot C) (hf : X.free) (hu : Gently C u)
    (h : X.admits t u) (ht : t < height C.row X.z C.label.a) :
    t ≤ Room.rate k C.eps * (2*u) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨_,hR,hD⟩ := C.room X.front X.rear
  obtain ⟨hw,hz,hT⟩ := C.bounds X.front X.rear
  have hr := Room.rate_pos k C.small
  have := X.sheet.std
  obtain ⟨a,b,ha,_,he,_,hb⟩ := Room.recenter X.sheet.calibrated hR hD
    X.sheet.covered hf X.sheet.horiz hw hz hT (hs.trans_lt hu.2.2.1)
  have hh := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs zero_le_two) hr.le)
  by_contra! ht'
  have hpos := sub_pos.mpr ((le_abs_self b).trans_lt (hh.trans_lt ht'))
  obtain ⟨w,hw',h'⟩ := hR.test X.sheet.calibrated X.sheet.covered hf X.sheet.unit
    ha hpos (he.trans_lt (hs.trans_lt hu.2.1))
  have hm : Above C.row X.w X.z (vector w) (1-u) := by
    exact ⟨h'.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left (he.trans hs) 1)
      (C.small.le.trans hT.1)).trans h'.2⟩
  have hi := X.barrier hu hm
  change Edge.cost (height C.row X.z) w = t-b at hw'
  rw [Edge.cost] at hw'
  have hneg := (neg_le_abs b).trans_lt (hh.trans_lt hu.2.2.2.2.2)
  linarith only [hi,hw',hneg,ht]

end Spot
end Peak.Channeled
end PMix.Fixed
