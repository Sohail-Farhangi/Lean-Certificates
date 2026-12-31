module

public import PCoeff.DefectFloor

/-! # The flat rectangles of a suspension -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}


def cell (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (i : Fin k) : Box W where
  a := x i
  b := height p z i
  ha := Z.widths _
  hb := Z.high _
  put q := P (L p x i+q.1) q.2
  m := hm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  hor := by
    intro u y s hu hu' hy
    rw [height_roof] at hy
    exact Z.along i u s y hu hu' hy
  ver := by
    intro u y t _ _ _
    exact Z.up _ _ _

variable (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))

/-- The total area is the normalizing denominator. -/
def Calibrated (T : ℝ) :=
  ∀ E, MeasurableSet E → T * μ.real E =
    ∑ i, volume.real ((cell Z hm i).pull E)

end Defect

end PMix.Fixed
