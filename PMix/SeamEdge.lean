module

public import PMix.SeamBottom
public import PMix.SeamTop

/-! # Crossing from the start of one tile to the next -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem edge {i j : Fin (n+1)} {y z : ℝ} {p : Strip B.r}
    (hp : p.val = (i,y)) (hq : (B.glue p).val = (j,z)) :
    C.H.move (B.w i) (C.put (B.L i) y) = C.put (B.L j) z := by
  have hh := C.along_lay p 0 (B.w p.val.1)
  rw [zero_add,← add_zero (B.w p.val.1),C.pass,
    C.lay_in p ⟨le_rfl,B.pos _⟩,C.lay_in (B.glue p) ⟨le_rfl,B.pos _⟩,hp,hq] at hh
  simpa only [add_zero] using hh

theorem bottom_step {y : ℝ} (hy : y ∈ Ico 0 (e:ℝ)) (i : Fin n) :
    C.H.move (B.w i.castSucc) (C.put (B.L i.castSucc) y) = C.put (B.L i.succ) y := by
  obtain ⟨p,hp,hq⟩ := B.glue_bottom i hy
  exact C.edge hp hq

theorem over_zero (i : Fin (n+1)) (y : ℝ) :
    C.put (B.L i) (B.r i+y) = C.put (B.R i) y := by
  simpa only [add_zero] using C.over (i := i) ⟨le_rfl,B.pos _⟩ y

theorem top_step {y : ℝ} (hy : y ∈ Ico (-(e:ℝ)) 0) (i : Fin n) :
    C.H.move (B.w i.succ) (C.put (B.R i.succ) y) = C.put (B.R i.castSucc) y := by
  obtain ⟨p,hp,hq⟩ := B.glue_top i hy
  rw [← C.over_zero,← C.over_zero i.castSucc]
  exact C.edge hp hq

end Rows
end Board
end PMix.Sectors
