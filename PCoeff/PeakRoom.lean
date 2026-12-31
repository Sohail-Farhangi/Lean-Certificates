module

public import PCoeff.PeakChannel
public import PCoeff.DefectDistinct
public import PCoeff.DefectRecenter
public import PCoeff.SplitTest

/-! # Geometric bounds on every chosen pressure chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend PMix.Zip
variable (C : Channeled π) {x z : Fin k → ℝ}

theorem room (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L) :
    ∃ t, Room C.label x z C.eps t ∧ Apart C.label x C.eps := by
  obtain ⟨t,h₁,h₂,h₃⟩ := C.zone.2 z hz
  have h := C.zone.1 x hx
  have H : Room C.label x z C.eps t := ⟨C.small,h₁,h.1,h₂,h₃⟩
  exact ⟨t,H,H.apart h⟩

open scoped Matrix
open Matrix

theorem bounds (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L) :
    ∑ i, x i = 1 ∧ ∑ i, height C.row z i = 1 ∧
      height C.row z ⬝ᵥ x ∈ Icc C.eps 1 := by
  have ht := area_normal C.cut C.standard hx hz
  refine ⟨hx.2.2,?_,C.short.le.trans ht.1,ht.2⟩
  rw [← total_eq]
  exact (source_base C.cut C.standard hz).2

end Peak.Channeled

end PMix.Fixed
