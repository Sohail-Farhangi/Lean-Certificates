module

public import PCoeff.PeakRoom
public import PCoeff.DefectDuration
public import PCoeff.TimeShort

/-! # Localizing a physical comparison at a single chart transition -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend PMix.Zip
open scoped Matrix
variable (C : Channeled π) {x z : Fin k → ℝ}
  {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {W : Axes μ} {P : ℝ → ℝ → X}
  {hm : Measurable (Function.uncurry P)} {s t : ℝ}


theorem detect {H : Block C.row C.L C.R 1}
    {Z : Floor W C.row (widthMap H x) z C.eps P}
    (hc : Calibrated Z hm (height C.row z ⬝ᵥ (widthMap H x)))
    (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hf : Room.Full C.row (widthMap H x) z P)
    (hs : Edge.Separated C.row (height C.row z)) (hh : horizontal W)
    (hμ : μ.real Set.univ = 1)
    (ht : Room.tick C.eps ≤ t) (ht' : t ≤ Room.tick C.eps * boost H z)
    (he : error W s t ≤ u) (hl : u < Room.fine k C.eps) :
    test C.row C.L C.R u (H 0) x z := by
  have hi := (width_apply C.cut H hx).1
  obtain ⟨t',h,D⟩ := C.room hi hz
  obtain ⟨h₀,h₁,hT⟩ := C.bounds hi hz
  have hr := boost_one C.cut C.standard hz H
  obtain ⟨w,hw,ha⟩ := Room.duration hc h D hf hs hh h₀ h₁ hT hμ hr ht ht' he hl
  apply mem_test.mpr
  exact ⟨_,cost_short C.cut C.standard hz (hw.trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ C.small.le C.short.le 3)
      (zero_le_one.trans hr))),ha⟩

end Peak.Channeled

end PMix.Fixed
