module

public import PMix.SectorLift
public import PMix.SectorDetails

/-! # The copy that crosses the edge -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)


theorem to_edge {x y : ℝ} (hx : x ∈ Ico 0 (e:ℝ))
    (hy : y + (B.gap:ℝ) ∈ Ico 0 B.D) :
    H.shift (B.width - e) (B.left C.put B.narrow x (y + B.gap)) =
      B.right C.put 0 (x - e) y := by
  have hw : x + ((B.width - e : K):ℝ) ∈ Ico 0 (B.w B.narrow.castSucc) := by
    change x + (B.w B.narrow.castSucc - (e:ℝ)) ∈ Ico 0 _
    exact ⟨by linarith [hx.1,B.wide B.narrow.castSucc],by linarith [hx.2]⟩
  rw [Board.left,C.along _ _ _ _ (B.short hx _) hw (B.upper _ hy),
    Board.right,Board.low,lower_zero,Fin.val_last,
    show B.L (Fin.last n) = _ from (congrArg B.L B.next.symm).trans (B.step B.narrow)]
  change C.put (B.L B.narrow.castSucc + (x + (B.w B.narrow.castSucc - (e:ℝ))))
    (B.a B.narrow.val + (y + (B.a n - B.a B.narrow.val))) = _
  congr 1 <;> ring

theorem across_edge {x y : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) (hy : y ∈ Ico 0 B.D)
    (hy' : y + (B.gap:ℝ) ∈ Ico 0 B.D) :
    H.shift B.width (B.left C.put B.narrow x (y + B.gap)) =
      B.left C.put (-2) x y := by
  apply (H.shift (-e)).injective
  have ht : y ∈ Ico (-B.low (-2)) (B.high (-2)) :=
    ⟨by linarith [B.low_ge (-2),B.band.pos,hy.1],hy.2.trans_le (B.high_ge _)⟩
  have h := C.west (-2) ⟨e,B.epos,le_rfl⟩ x y hx ht
  simp only [sector,ite_eq_right (not_lt.mpr hy.1),neg_add_cancel] at h
  rw [← H.add,← sub_eq_add_neg,C.to_edge hx hy',h]

end Chart
end PMix.Sectors
