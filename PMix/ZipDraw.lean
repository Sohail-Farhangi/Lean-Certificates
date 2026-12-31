module

public import PMix.ZipRealizes

/-! # A representation on the base determines the map at every height -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

def draw (C : B.Rows) (P : ℝ → ℝ → X) (z : C.Points) : X :=
  P (C.top z.val.1).val z.val.2

namespace Over
variable (E : Over B P) (C : B.Rows)
include E

theorem draw_base (x : Strip B.w) (t : ℝ) :
    draw C P (C.put (C.top x).val t) = P (C.top x).val t := by
  let G (p : Strip B.w × ℝ) := P (C.top p.1).val p.2
  have hg (p : Strip B.w × ℝ) : G (C.upMap.deck p) = G p := by
    change P (C.top (C.upMap.base p.1)).val (p.2 - B.r p.1.val.1) = P (C.top p.1).val p.2
    rw [C.enter,C.bottom_eq,C.top_eq,← E _ _ p.1.property,add_sub_cancel]
  rw [C.put_top,RoofMap.Drawing.put,RoofMap.realize_coord]
  exact RoofMap.realizes (R := C.upMap) hg (x,t)

theorem draw_put {x : ℝ} (hx : x ∈ Ico 0 B.W) (t : ℝ) :
    draw C P (C.put x t) = P x t := by
  have hv := E.draw_base C (C.top.symm ⟨x,hx⟩) t
  rw [Equiv.apply_symm_apply] at hv
  exact hv

end Over
end PMix.Zip
