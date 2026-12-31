module

public import PMix.SeamPoints

/-! # Unfolded coordinates on the actual suspension -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem basePoint_eq (p : Ico 0 B.W) : basePoint (B := B) p.val = p := by
  simp [basePoint,p.property]

theorem put_top (p : Strip B.w) (y : ℝ) :
    C.put (C.top p).val y =
      (RoofMap.realize (R := C.upMap) (Equiv.refl C.Points)).put p y := by
  rw [put,basePoint_eq,Equiv.symm_apply_apply]

theorem put_inside (p : C.Points) :
    C.put (C.top p.val.1).val p.val.2 = p := by
  rw [C.put_top]
  exact RoofMap.realize_put (Equiv.refl C.Points) p

theorem put_over (p : Strip B.w) (y : ℝ) :
    C.put (C.top p).val (B.r p.val.1+y) = C.put (C.bottom p).val y := by
  rw [← C.enter,C.put_top,C.put_top]
  exact RoofMap.Drawing.cross _ p y

theorem coords {i : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    C.put (B.L i+x) y = (⟨(⟨(i,x),hx⟩,y),hy⟩ : C.Points) :=
  C.put_inside (⟨(⟨(i,x),hx⟩,y),hy⟩ : C.Points)

theorem on_tile {i : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    C.read (C.put (B.L i+x) y) = (B.L i+x,y) := by
  rw [C.coords hx hy]
  rfl

theorem over {i : Fin (n+1)} {x : ℝ} (hx : x ∈ Ico 0 (B.w i)) (y : ℝ) :
    C.put (B.L i+x) (B.r i+y) = C.put (B.R i+x) y :=
  C.put_over ⟨(i,x),hx⟩ y

end Rows
end Board
end PMix.Sectors
