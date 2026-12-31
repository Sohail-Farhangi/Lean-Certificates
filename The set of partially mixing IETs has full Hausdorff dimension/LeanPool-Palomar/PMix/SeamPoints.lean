module

public import PMix.SeamVertical
public import PMix.SuspensionEquiv

/-! # One space of points for both directions -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)

abbrev Points := C.upMap.Phase

def swap : B.acrossMap.Phase ≃ C.Points where
  toFun p :=
    ⟨(⟨(p.val.1.val.1,p.val.2),p.property⟩,p.val.1.val.2),p.val.1.property⟩
  invFun p :=
    ⟨(⟨(p.val.1.val.1,p.val.2),p.property⟩,p.val.1.val.2),p.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def H := (RoofMap.realize C.swap).flow
def V := (RoofMap.realize (R := C.upMap) (Equiv.refl C.Points)).flow

def basePoint (x : ℝ) : Ico 0 B.W :=
  if h : x ∈ Ico (0:ℝ) B.W then ⟨x,h⟩ else ⟨0,le_rfl,
    (B.pos 0).trans_le (by linarith [(B.baseL 0).1,(B.baseL 0).2])⟩

def put (x y : ℝ) : C.Points :=
  (RoofMap.realize (R := C.upMap) (Equiv.refl C.Points)).put (C.top.symm (basePoint (B := B) x)) y

def read (p : C.Points) := ((C.top p.val.1).val,p.val.2)

theorem up (x y b : ℝ) : C.V.move b (C.put x y) = C.put x (y+b) :=
  RoofMap.Drawing.on_put _ _ _ _

end Rows
end Board
end PMix.Sectors
