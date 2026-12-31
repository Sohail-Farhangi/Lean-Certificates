module

public import PMix.PeriodSteps

/-! # Vertical motion modifies the two coordinates by a single period -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
def v (B : Board e n) (i : Fin (n+1)) := B.L i - B.R i

namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem deck_period (p : Strip B.w × ℝ) :
    ∃ c, (C.upMap.deck p).2 - p.2 = Period.coord B.r c ∧
      (C.top (C.upMap.deck p).1).val - (C.top p.1).val = Period.coord B.v c := by
  refine ⟨-(Pi.single p.1.val.1 1),?_,?_⟩
  · rw [map_neg,Period.single]
    change p.2 - B.r p.1.val.1 - p.2 = _
    ring
  change (C.top (C.upMap.base p.1)).val - _ = _
  rw [C.enter,C.top_eq,C.bottom_eq,map_neg,Period.single,v]
  ring

theorem period (p : C.Points) (t : ℝ) :
    ∃ c, (C.read (C.V.move t p)).2 - ((C.read p).2 + t) = Period.coord B.r c ∧
      (C.read (C.V.move t p)).1 - (C.read p).1 = Period.coord B.v c := by
  unfold V
  rw [RoofMap.realize_time]
  exact Period.powers (E := C.upMap.deck) (f := Prod.snd)
    (g := fun z ↦ (C.top z.1).val) C.deck_period (RoofMap.translate t p.val)
    (C.upMap.exponent (RoofMap.translate t p.val))

end Rows
end Board
end PMix.Sectors
