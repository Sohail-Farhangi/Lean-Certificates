module

public import PCoeff.DockStart

/-! # No two proper cuts in first returns have overlapping coordinates -/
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


namespace Port
variable {d c : Port r A J p}

theorem eq (C : Return.Cut r A J) (hc : Clean (A++J)) (hr : r.Valid)
    (hd : (x,z) ∈ d.cell) (he : (x,z) ∈ c.cell) : d = c := by
  have hs : d.start = c.start :=
    (le_total d.start.length c.start.length).elim
      (fun h ↦ (start_eq C hc hr hd he h).symm) (start_eq C hc hr he hd)
  have hg : d.gap = c.gap := by
    by_contra h
    have hu := d.origin hd.1
    rw [hs] at hu
    exact disjoint_left.mp (FirstGap.disjoint C.left C.right h) hu (c.origin he.1)
  apply Port.ext hs _ hg
  have hh := d.complete
  rw [hs,hg,← c.complete] at hh
  exact List.append_cancel_left hh

theorem disjoint (C : Return.Cut r A J) (hc : Clean (A++J)) (hr : r.Valid) :
    Pairwise (Function.onFun Disjoint (fun d : Port r A J p ↦ d.cell)) :=
  fun _ _ h ↦ disjoint_left.mpr fun a hd he ↦ h (eq C hc hr (x:=a.1) (z:=a.2) hd he)

end Port

end Dock
end PMix.Fixed
