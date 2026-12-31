module

public import PCoeff.FabricTurn
public import PCoeff.FabricField
public import PCoeff.FabricTimed
public import PCoeff.DefectLocateBox

/-! # Finite fibers at the corners of a split sheet -/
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


theorem kd : B.d ∈ B.field := by
  apply Subfield.subset_closure
  exact .inr (mem_insert _ _)
theorem kg : B.g ∈ B.field := by
  apply Subfield.subset_closure
  exact .inr (.inr rfl)

def radius : B.field := ⟨B.d,B.kd⟩
theorem radius_pos : 0 < B.radius := B.room.pos
abbrev fiber (p : Corner B.radius) :=
  (fun i ↦ B.knot i p.1.val p.2.val) '' {i | i ≠ B.b}

theorem fiber_finite (p : Corner B.radius) : (B.fiber p).Finite :=
  (Set.toFinite _).image _

theorem knot_coords (hi : i ≠ B.b) (hu : u ∈ Ico 0 B.d) (hv : v ∈ Ico 0 B.d) :
    B.label (B.knot i u v) = i ∧ B.read (B.knot i u v) = (B.L i+u,B.high i+v) := by
  have hx : u ∈ Ico 0 (B.w i) := ⟨hu.1,hu.2.trans_le (B.room.wide _)⟩
  have hd : B.d ≤ -B.low i := le_trans
    (by linarith only [B.room.good,B.room.small]) (B.room.deep i hi)
  have hy : B.high i+v ∈ Ico 0 (B.r i) := by
    rw [B.r_eq]
    exact ⟨add_nonneg (B.above _) hv.1,by linarith only [hv.2,hd]⟩
  exact ⟨by rw [knot,B.coords hx hy]; rfl,B.on_tile hx hy⟩

theorem fiber_apart (p q : Corner B.radius) (a : B.Points)
    (hp : a ∈ B.fiber p) (hq : a ∈ B.fiber q) : p = q := by
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨j,hj,he⟩ := hq
  have ha := B.knot_coords hi p.1.property p.2.property
  have hb := B.knot_coords hj q.1.property q.2.property
  have ij := hb.1.symm.trans ((congrArg B.label he).trans ha.1)
  subst j
  have hh := ha.2.symm.trans ((congrArg B.read he.symm).trans hb.2)
  exact Prod.ext (Subtype.ext (add_left_cancel (Prod.mk.inj hh).1))
    (Subtype.ext (add_left_cancel (Prod.mk.inj hh).2))

end Sheet

end Fabric

end PMix.Fixed
