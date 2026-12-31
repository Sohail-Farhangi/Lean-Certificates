module

public import PCoeff.Exceptional

/-! # From an arbitrary starting vertex to infinitely many returns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}


def History (p r : Rows (Fin k)) (y x : Space k) : Prop :=
  ∃ l, Walk p l r ∧ y = project (product ℝ l) x

def visits (p r : Rows (Fin k)) (J : List (Arrow (Fin k))) (y : Space k) :=
  {x ∈ slice J | History p r y x}

theorem History.append (h : History p r y x) (hl : Walk r l r) (hz : z ∈ simplex k)
    (he : project (product ℝ l) z = x) : History p r y z := by
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨v++l,hv.append hl,?_⟩
  rw [hv',← he,hl.positiveColumns.compose hz,product_append]

theorem History.reenter (h : History p r y x) (hx : x ∈ simplex k) :
    y ∈ reenter {x} := by
  obtain ⟨l,hl,rfl⟩ := h
  exact projected hl hx rfl

include C

theorem enter (hp : Reach r p) (hy : y ∈ simplex k) (he : y ∉ exceptional r A J) :
    (visits p r J y).Nonempty := by
  have : NeZero k := C.ne
  have hs : y ∈ seen r (J++A++J) p := by
    refine returns (Walk.nil p) hp hy ?_
    simpa [product,project,SectionMap.mass,hy.2] using he
  obtain ⟨l,hl,hu⟩ := mem_seen.mp hs
  rw [← List.append_assoc,← List.append_assoc] at hu
  have ht : y ∈ slice (l++J) := ⟨C.left.raw_prefix (C.right.raw_prefix hu),hy⟩
  rw [← hl.slice_project C.right] at ht
  obtain ⟨x,hx,hx'⟩ := ht
  exact ⟨x,hx,l,hl,hx'.symm⟩

theorem advance (he : y ∉ exceptional r A J) (hx : x ∈ visits p r J y) :
    ∃ i : Gaps r A J, ∃ z ∈ visits p r J y, project (returnMatrix i) z = x := by
  have : NeZero k := C.ne
  have hs : x ∈ seen r (J++A++J) r := by
    obtain ⟨l,hl,hl'⟩ := hx.2
    exact returns hl (reach_self _) hx.1.2 (hl' ▸ he)
  obtain ⟨i,hi⟩ := gap_after_seen C.left C.right hx.1.1 hs
  have ht : x ∈ slice (marked A J i.val) := ⟨hi,hx.1.2⟩
  rw [← branch_image C.left C.right i] at ht
  obtain ⟨z,hz,hz'⟩ := ht
  exact ⟨i,z,⟨hz,hx.2.append (segment_walk C.left C.right i.property.1) hz.2 hz'⟩,hz'⟩

end Return

end PMix.Fixed
