module

public import PCoeff.FabricRect

/-! # Isolating the action on one set of corner offsets -/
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


theorem mesh : Triad.Mesh B.action B.fiber covers B.rect := by
  refine ⟨B.fiber_finite,B.fiber_apart,?_,B.rect_rest,?_,?_⟩
  · exact fun t ↦ box_act B.east B.north B.shifts t.1 t.2
  · rintro t p h _ ⟨i,hi,rfl⟩
    rw [B.rect_on t p h hi]
    by_cases hh : B.left (B.other.symm i) = B.b
    · rw [hh,B.merge p.1.property]
      exact ⟨B.a,B.neq,rfl⟩
    exact ⟨_,hh,rfl⟩
  rintro t s p h h' _ ⟨i,hi,rfl⟩
  rw [B.rect_on t p h hi,B.rect_on s p h' hi]

abbrev wheel := B.turnAt B.d B.d

theorem isolate (p : Corner B.radius) :
    ∃ e : Equiv.Perm B.Points, Acts B.action e ∧ EqOn e B.wheel (B.fiber p) ∧
      ∀ a, a ∉ B.fiber p → e a = a :=
  B.mesh.isolate B.shifts (big_covers B.radius_pos) (split_box B.radius_pos) p

end Sheet

end Fabric

end PMix.Fixed
