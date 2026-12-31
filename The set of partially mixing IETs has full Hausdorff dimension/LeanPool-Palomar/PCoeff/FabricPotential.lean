module

public import PCoeff.FabricPairs
public import PCoeff.FabricRelation

/-! # Corrected horizontal displacement on general suspension charts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (C : Sheet k)

open PMix.Variation PMix.Observation


def v (i : Fin k) := C.L i - C.R i

theorem deck_period (p : Strip C.w × ℝ) :
    ∃ c, (C.upMap.deck p).2 - p.2 = Period.coord C.r c ∧
      (C.top (C.upMap.deck p).1).val - (C.top p.1).val = Period.coord C.v c := by
  refine ⟨-(Pi.single p.1.val.1 1),?_,?_⟩
  · rw [map_neg,Period.single]
    change p.2 - C.r p.1.val.1 - p.2 = _
    ring
  change (C.top (C.upMap.base p.1)).val - _ = _
  rw [C.enter,C.top_eq,C.bottom_eq,map_neg,Period.single,v]
  ring

theorem common_period (p : C.Points) (t : ℝ) :
    ∃ c, (C.read (C.V.move t p)).2 - ((C.read p).2 + t) = Period.coord C.r c ∧
      (C.read (C.V.move t p)).1 - (C.read p).1 = Period.coord C.v c := by
  unfold V
  rw [RoofMap.realize_time]
  exact Period.powers (E := C.upMap.deck) (f := Prod.snd)
    (g := fun z ↦ (C.top z.1).val) C.deck_period (RoofMap.translate t p.val)
    (C.upMap.exponent (RoofMap.translate t p.val))


theorem potential_sub (hs : Edge.Separated C.row (height C.row C.z))
    {y z : ℝ} {c : Fin k → ℤ} (h : z - y = Period.coord C.r c) :
    Period.potential C.r C.v z - Period.potential C.r C.v y = Period.coord C.v c := by
  have he : Period.coord C.r (Period.index C.r z - Period.index C.r y) = Period.coord C.r c := by
    rw [map_sub,Period.index_coord,Period.index_coord,Period.orbit_same C.r h,← h]
    ring
  rw [Period.potential,Period.potential,← map_sub]
  rw [show C.v = height C.row C.w from funext fun i ↦ (Defect.height_roof _ _ _).symm]
  rw [show C.r = height C.row C.z from funext fun i ↦ (Defect.height_roof _ _ _).symm] at he
  exact transfer_height C.valid hs he _

end Sheet

end Fabric

end PMix.Fixed
