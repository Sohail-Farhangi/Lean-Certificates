module

public import PMix.SeamCut
public import PMix.SeamSigned
public import PMix.SuspensionDrawing

/-! # A horizontal step between vertical strips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)



def leftJoin := B.signed B.low B.high B.left_length
def rightJoin := B.signed B.loR B.hiR B.right_length

def glue : Equiv.Perm (Strip B.r) :=
  ((((B.stack false).symm.trans B.rightJoin).trans B.west.symm).trans B.leftJoin.symm).trans
    (B.stack true)

def acrossMap : RoofMap (Strip B.r) where
  base := B.glue
  roof p := B.w p.val.1
  lower := e
  pos := B.epos
  bound p := (B.wide p.val.1).le

def westLeft (p : SignedStrip B.low B.high) : Strip B.r := B.stack true (B.leftJoin.symm p)
def westRight (p : SignedStrip B.low B.high) : Strip B.r :=
  B.stack false (B.rightJoin.symm (B.west p))

theorem glue_eq (p : SignedStrip B.low B.high) :
    B.glue (B.westRight p) = B.westLeft p := by
  simp [glue,westRight,westLeft]

theorem left_eq (p : SignedStrip B.low B.high) :
    (B.westLeft p).val = B.splitRaw true (p.val.1,B.low p.val.1 + p.val.2) := rfl

def farIndex (i : Fin n) (y : ℝ) := if y < 0 then i-1 else i+1

theorem right_eq (p : SignedStrip B.low B.high) :
    (B.westRight p).val = B.splitRaw false
      (farIndex p.val.1 p.val.2,B.low (sector p.val.1 p.val.2) + p.val.2) := by
  let i := p.val.1
  let y := p.val.2
  change B.splitRaw false (farIndex i y,B.low (farIndex i y + 1) + y) = _
  have he : farIndex i y + 1 = sector i y := by
    unfold farIndex sector
    split
    · exact sub_add_cancel i 1
    rw [add_assoc,one_add_one_eq_two]
  rw [he]

end Board
end PMix.Sectors
