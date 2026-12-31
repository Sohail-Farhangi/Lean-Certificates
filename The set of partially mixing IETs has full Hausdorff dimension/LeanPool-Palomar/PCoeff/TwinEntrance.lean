module

public import PCoeff.DockAngular
public import PCoeff.TwinShort

/-! # Recovering both split endpoints from a port event -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


def Port.block (D : Port r A J p) : Block r A J 1 := fun _ ↦ D.gap

theorem Port.form (D : Port r A J p) : spell D.block = D.start ++ D.rest := by
  rw [spell_one,D.complete]; rfl

theorem Port.tile_eq (D : Port r A J p) (hx : x ∈ slice J) :
    x ∈ raw (marked A J D.gap.val) ↔ x ∈ tile D.block := by
  change _ ↔ x ∈ slice (spell D.block ++ J)
  rw [spell_one]
  exact (and_iff_left hx.2).symm

theorem Port.exit (D : Port r A J p) (C : Return.Cut r A J) (hx : x ∈ slice J)
    (hm : x ∈ raw (marked A J D.gap.val)) :
    ∃ y ∈ slice J, widthMap D.block y = x := by
  have hh := (D.tile_eq hx).mp hm
  rw [← C.proj] at hh
  exact hh

theorem Port.widths (D : Port r A J p) (C : Return.Cut r A J)
    (hm : x ∈ raw (marked A J D.gap.val)) :
    Widths D.start x (undo D.start x) := by
  have hh := Walk.raw_prefix (D.right.append C.right)
    (show x ∈ raw (D.start ++ (D.rest++J)) by rwa [← List.append_assoc,D.complete])
  obtain ⟨y,hy⟩ := D.left.mem_raw.mp hh
  have hm := (D.left.width_iff.mp hy).2
  have hu := congrArg (undo D.start) hm
  rw [cancel' D.left] at hu
  rwa [hu]

end Dock
end PMix.Fixed
