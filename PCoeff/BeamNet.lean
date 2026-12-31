module

public import PCoeff.BeamRepeat
public import PCoeff.BeamRewind

/-! # An exceptional set working for every bounded vertical delay -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


variable {N : ℕ}

def net (W : Axes μ) (s g h : ℝ) (n N : ℕ) :=
  repeatSet W.V h N (repeatSet W.H (-g) N (lapse W |s| h n))

omit [IsFiniteMeasure μ] in
theorem net_meas (W : Axes μ) (s g h : ℝ) (n N : ℕ) :
    MeasurableSet (net W s g h n N) :=
  repeat_meas (fun s ↦ (W.ver s).measurable)
    (repeat_meas (fun s ↦ (W.hor s).measurable) (measurable_lapse ..) _ _) _ _

theorem net_price (W : Axes μ) (s g h t : ℝ) (n N : ℕ) :
    μ.real (net W s g h n N) ≤ (N+1)*((N+1)*(4*n*error W s t)) := by
  apply le_trans (repeated W.ver
    (repeat_meas (fun s ↦ (W.hor s).measurable) (measurable_lapse ..) _ _) _ _)
  have hN : 0 ≤ (N:ℝ)+1 := by positivity
  exact mul_le_mul_of_nonneg_left ((repeated W.hor (measurable_lapse ..) _ _).trans
    (mul_le_mul_of_nonneg_left (rate W s h t n) hN)) hN

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem outside (hp : p ∉ net W s g h n N) (hm : m ≤ N) (j : ℕ) (hj : j ≤ N) :
    W.H.move (j*(-g)) (W.V.move (m*h) p) ∉ lapse W |s| h n :=
  fun hh ↦ hp (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr (by omega),mem_iUnion₂.mpr
    ⟨j,Finset.mem_range.mpr (by omega),hh⟩⟩)

end Beam
end Defect
end PMix.Fixed
