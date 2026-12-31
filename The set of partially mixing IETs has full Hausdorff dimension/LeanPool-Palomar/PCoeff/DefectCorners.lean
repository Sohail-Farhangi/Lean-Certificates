module

public import PCoeff.DefectStruck
public import PCoeff.DefectZipRear
public import PCoeff.DefectZip
public import PCoeff.DefectPulse

/-! # Both chosen corners trigger the square test -/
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

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (hc : Calibrated Z hm T) (h : Room m x z d g)

namespace Room

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem corners (hc : Calibrated Z hm T) (h : Room m x z d g)
    (hs : Separated p (height p z)) (he : e ∈ Ioc 0 d)
    (hu : u ∈ Ico 0 e) (hv : v ∈ Ico 0 e) :
    P (L p x m.l+u) (L p z m.l+v) ∈ clash W (-e) (-e) ∧
    P (L p x m.r+u) (L p z m.r+v) ∈ clash W (-e) (-e) := by
  have hg : d ≤ 4*g := by linarith only [h.good,h.small]
  have hr (i : Fin k) : d ≤ height p z i := by rw [height_roof]; exact hg.trans (h.tall _)
  obtain ⟨ha,hb⟩ := m.axis.mid m.hl
  obtain ⟨ha',hb'⟩ := m.axis.mid m.hr
  exact ⟨(hc.seamBack (le_refl T) h.pos h.wide hr (m.rear x Z.widths) hs
    (hg.trans (h.high _ ha).1) (hg.trans (h.deep _ hb)) (h.left _ ha)).struck he hu hv,
    (hc.seam (le_refl T) h.pos h.wide hr (m.fore x Z.widths) hs
    (hg.trans (h.high _ ha').1) (hg.trans (h.deep _ hb')) (h.right _ hb')).struck he hu hv⟩

end Room

end Defect

end PMix.Fixed
