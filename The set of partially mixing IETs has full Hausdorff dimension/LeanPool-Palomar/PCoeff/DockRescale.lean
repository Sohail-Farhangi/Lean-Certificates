module

public import PCoeff.DockEnter
public import PCoeff.ShellReturn
public import PCoeff.EdgeScale

/-! # Raw coordinates at an intermediate cut -/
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


def shift (l : List (Arrow (Fin k))) (a : Space k × Space k) := (undo l a.1,undo l a.2)

theorem shift_volume (h : Walk r l p) : MeasurePreserving (shift l) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (volume_inverse h).prod (volume_inverse h)

theorem shift_area (h : Walk r l p) (hr : r.Valid) (x z : Space k) :
    pairing (row p) (undo l x) (undo l z) = pairing (row r) x z := by
  have he := Edge.transport_area h hr (undo l x) z
  rw [cancel h] at he
  exact he.symm

theorem raw_rescale (h : Walk r l p) (v : List (Arrow (Fin k))) :
    undo l x ∈ raw v ↔ x ∈ raw (l++v) := by
  rw [raw_append]
  constructor
  · exact fun hx ↦ ⟨_,hx,cancel h _⟩
  rintro ⟨y,hy,rfl⟩
  rwa [cancel' h]

theorem Port.move (d : Port r A J p) : shift d.start a ∈ d.cell ↔
    a.1 ∈ raw (marked A J d.gap.val) ∧ a.2 ∈ past r A := by
  rw [marked,← d.complete,List.append_assoc]
  exact and_congr (raw_rescale d.left _) (past_join d.left _)

end Dock
end PMix.Fixed
