module

public import PMix.PeriodErgodic

/-! # Diagonal criterion from countably many heights -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Filter
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem height_law [Countable K] {ν : Measure C.Pair} [IsFiniteMeasure ν]
    (hm : ν.map Prod.snd ≪ C.area)
    (hp : ∀ a, MeasurePreserving (Prod.map (C.H.move a) (C.H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (C.V.move b) (C.V.move b)) ν ν)
    (he : C.VErgodic ν) {D : Set ℝ} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  obtain ⟨_,hs,hh⟩ := C.displacement_set he hD hd
  exact C.offset_law hm hp vp hs hh

end Rows
end Board
end PMix.Sectors
