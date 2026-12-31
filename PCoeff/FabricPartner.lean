module

public import PCoeff.FabricLink
public import PCoeff.DefectCorners

/-! # Two marked corners supply partners for every interior corner -/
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
variable (B : Sheet k)

open PMix.Sectors.Motion Defect
variable {s v : ℝ}


theorem partner (hs : Edge.Separated B.row (height B.row B.z))
    (p : Corner B.radius) (i : Fin k) :
    ∃ j, j ≠ B.a ∧ j ≠ B.b ∧ i ≠ j ∧ B.mobileAt p j := by
  obtain ⟨h₁,h₂⟩ := Room.corners B.calibrated B.room hs ⟨B.room.pos,le_rfl⟩
    p.1.property p.2.property
  obtain ⟨h₃,h₄⟩ := B.m.axis.mid B.m.hl
  obtain ⟨h₅,h₆⟩ := B.m.axis.mid B.m.hr
  by_cases h : i = B.m.l
  · have he : B.m.l ≠ B.m.r := fun hh ↦ (lt_irrefl _) (hh ▸ B.m.order B.w B.pos)
    exact ⟨_,h₅,h₆,h.symm ▸ he,(B.turn_ne _ _ _).mpr h₂⟩
  exact ⟨_,h₃,h₄,h,(B.turn_ne _ _ _).mpr h₁⟩

theorem stays_inside (hs : Edge.Separated B.row (height B.row B.z))
    (hd : Order.Distinct B.row B.b B.w B.d)
    (p : Corner B.radius) (ha : i ≠ B.a) (hb : i ≠ B.b) : B.stays p i := by
  by_cases hm : B.mobileAt p i
  · obtain ⟨j,hj,hj',hne,hm'⟩ := B.partner hs p i
    rcases lt_trichotomy (B.L i) (B.L j) with h|h|h
    · exact (B.linked p (B.room.lane hd ha hj hj' h) hb hj' hm hm').1
    · exact False.elim (hne (B.separate ⟨le_rfl,B.pos i⟩ ⟨le_rfl,B.pos j⟩ (by simp [h])))
    exact (B.linked p (B.room.lane hd hj ha hb h) hj' hb hm' hm).2
  unfold stays
  rw [not_ne_iff.mp hm]
  exact root_mem _ _

end Sheet

end Fabric

end PMix.Fixed
