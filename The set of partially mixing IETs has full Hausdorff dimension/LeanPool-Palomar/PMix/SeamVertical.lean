module

public import PMix.SectorBaseCorner
public import PMix.SeamRows
public import PMix.SeamHorizontal

/-! # Vertical suspension of the base exchange -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable {B : Board e n}




namespace Rows
variable (C : B.Rows)

def top : Strip B.w ≃ Ico 0 B.W :=
  Equiv.ofBijective _ (B.interval_equiv (c := B.L) (fun p ↦ B.inside p.property) C.left)

def bottom : Strip B.w ≃ Ico 0 B.W :=
  Equiv.ofBijective _ (B.interval_equiv (c := B.R)
    (fun p ↦ B.right_inside p.property) C.right)

def upMap : RoofMap (Strip B.w) where
  base := C.bottom.trans C.top.symm
  roof p := B.r p.val.1
  lower := B.D
  pos := B.band.pos
  bound p := B.large p.val.1

theorem top_eq (p : Strip B.w) : (C.top p).val = B.L p.val.1 + p.val.2 := rfl
theorem bottom_eq (p : Strip B.w) : (C.bottom p).val = B.R p.val.1 + p.val.2 := rfl

theorem enter (p : Strip B.w) :
    C.top (C.upMap.base p) = C.bottom p := by
  exact C.top.apply_symm_apply (C.bottom p)

include C in
theorem separate {i j : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.w j)) (hh : B.L i + x = B.L j + y) : i = j := by
  have he := C.top.injective (a₁ := ⟨(i,x),hx⟩) (a₂ := ⟨(j,y),hy⟩) (Subtype.ext hh)
  exact congrArg (fun p : Strip B.w ↦ p.val.1) he

end Rows
end Board
end PMix.Sectors
