module

public import PMix.BackStationary

/-! # Turning a continuous family of probability laws into a kernel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

open ProbabilityTheory
variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] [HasOuterApproxClosed Y]

theorem kernel_meas {F : X → ProbabilityMeasure Y} (h : Continuous F) :
    Measurable (fun x ↦ (F x : Measure Y)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen _
  intro s hs
  have hl : LowerSemicontinuous (fun x ↦ (F x : Measure Y) s) :=
    lowerSemicontinuous_iff_le_liminf.mpr fun x ↦
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h.tendsto x) hs
  exact hl.measurable

def kernel {F : X → ProbabilityMeasure Y} (h : Continuous F) : Kernel X Y :=
  ⟨fun x ↦ (F x : Measure Y),kernel_meas h⟩

instance {F : X → ProbabilityMeasure Y} (h : Continuous F) : IsMarkovKernel (kernel h) :=
  ⟨fun x ↦ (F x).property⟩

end PMix.Weak
