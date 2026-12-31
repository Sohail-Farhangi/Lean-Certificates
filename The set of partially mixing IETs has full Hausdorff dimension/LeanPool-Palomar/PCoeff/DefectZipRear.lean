module

public import PCoeff.DefectCharge
public import PCoeff.DefectLower
public import PCoeff.DefectUpper
public import PCoeff.DefectRear
public import PCoeff.DefectShort

/-! # Realizing the seam defined from the bottom order -/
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

variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (h : Calibrated Z hm T)


def Calibrated.seamBack (h : Calibrated Z hm T) (hK : T ≤ K) (hd : 0 < d)
    (hx : ∀ i, d ≤ x i) (hr : ∀ i, d ≤ height p z i)
    (hb : BackBreak p x i j) (hs : Separated p (height p z))
    (h₁ : d ≤ L p z j) (h₂ : d ≤ -R p z j) (h₃ : d ≤ L p x j) :
    Seam W d K where
  put u y := P (L p x j+u) (L p z j+y)
  left a y := P (L p x j-a) (L p z j+y)
  right a y := P (R p x j-a) (R p z j+y)
  sep a ha t := Z.separate_back hb hs hd hr ⟨ha.1,ha.2.trans (hx i)⟩ (ha.2.trans h₃) t
  along := by
    intro u t y
    rw [Z.up,add_assoc]
  past := by
    intro u t y
    rw [Z.up,add_assoc]
  below := fun _ ha _ hu _ hy ↦ Z.lower j (hx j) h₁ ha hu hy
  above := fun _ ha _ hu _ hy ↦ Z.upper j (hx j) h₂ ha hu hy
  area := fun _ ha _ hb ↦ h.charge hK j (hx j) h₁ ha hb

end Defect

end PMix.Fixed
