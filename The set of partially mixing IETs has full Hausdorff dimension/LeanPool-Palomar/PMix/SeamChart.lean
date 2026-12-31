module

public import PMix.SeamFlat

/-! # The suspension gives a full reversal chart -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


/-- The rectangle chart for the two motions, including the entire common base band. -/
def chart : Chart B (Motion.horizontal C.H C.V K) (Motion.vertical C.H C.V K) where
  put := C.put
  read := C.read
  onTile _ _ _ hx hy := C.on_tile hx hy
  disjoint _ _ _ _ hx hy := C.separate hx hy
  full p := ⟨p.val.1.val.1, p.val.1.val.2,p.val.2,p.val.1.property,p.property,
    (C.put_inside p).symm⟩
  up x _ y b := C.up x y b.val
  over _ _ hx y := C.over hx y
  flat _ _ a hx ht hy := C.flat (t := a.val) hx ht hy
  along _ _ _ a hx ht hy := C.along (t := a.val) hx ht hy
  west _ a _ _ hx hy := C.west (a := a.val.val) a.property.2 hx hy

end Rows
end Board
end PMix.Sectors
