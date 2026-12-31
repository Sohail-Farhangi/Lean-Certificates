module

public import PMix.SeamPlace

/-! # Horizontal coordinates for interior motions and seam crossings -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


def lay (p : Strip B.r) (x : ℝ) : C.Points :=
  (RoofMap.realize C.swap).put p x

theorem lay_in (p : Strip B.r) {x : ℝ} (hx : x ∈ Ico 0 (B.w p.val.1)) :
    C.lay p x = C.put (B.L p.val.1+x) p.val.2 := by
  rw [C.coords hx p.property]
  exact RoofMap.realize_put C.swap (⟨(p,x),hx⟩ : B.acrossMap.Phase)

theorem pass (p : Strip B.r) (x : ℝ) :
    C.lay p (B.w p.val.1+x) = C.lay (B.glue p) x :=
  RoofMap.Drawing.cross _ _ _

theorem along_lay (p : Strip B.r) (x t : ℝ) :
    C.H.move t (C.lay p x) = C.lay p (x+t) :=
  RoofMap.Drawing.on_put _ _ _ _

theorem along {i : Fin (n+1)} {x y t : ℝ}
    (hx : x ∈ Ico 0 (B.w i)) (ht : x + t ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    C.H.move t (C.put (B.L i+x) y) = C.put (B.L i+(x+t)) y := by
  let p : Strip B.r := ⟨(i,y),hy⟩
  have hh := C.along_lay p x t
  rw [C.lay_in p hx,C.lay_in p ht] at hh
  exact hh

theorem one_step (p : SignedStrip B.low B.high) (x t : ℝ) :
    C.H.move t (C.lay (B.westLeft p) x) =
      C.lay (B.westRight p) (B.w (B.westRight p).val.1 + (x+t)) := by
  rw [C.along_lay,C.pass,B.glue_eq]

end Rows
end Board
end PMix.Sectors
