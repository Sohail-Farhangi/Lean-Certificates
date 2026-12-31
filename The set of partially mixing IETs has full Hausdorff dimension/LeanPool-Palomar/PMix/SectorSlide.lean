module

public import PMix.SectorSlits

/-! # Following a loop west, south, east and north -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Slits
variable (S : Slits H V e n)

theorem slide (i j : Fin n) (t : Boxes e) {x y : ℝ}
    (hx : x ∈ Ico 0 (t.1.val:ℝ)) (hy : y ∈ Ico (-S.low i) (S.high i))
    (hl : -S.low j ≤ y - t.2.val) (hh : y < S.high j)
    (hr : -S.low (sector i y) ≤ y - t.2.val)
    (hu : y < S.high (sector i y - 2))
    (hj : sector j (y - t.2.val) = sector i y) :
    turn H V t (S.left i x y) = S.left j x y := by
  have ha := limits t.1
  have hb := limits t.2
  have he : x ∈ Ico 0 (e:ℝ) := ⟨hx.1,hx.2.trans_le ha.2⟩
  have hg : x - t.1.val ∈ Ico (-(e:ℝ)) 0 := ⟨by linarith [hx.1],sub_neg.mpr hx.2⟩
  have hb' : y - t.2.val ∈ Ico (-S.low j) (S.high j) := ⟨hl,by linarith⟩
  have hw := S.west j t.1 x (y - t.2.val) hx hb'
  rw [hj] at hw
  simp only [turn,box,Equiv.trans_apply]
  rw [S.west i t.1 x y hx hy,S.southR _ t.2 _ _ hg hr hu,← hw,
    ← S.southL j t.2 _ _ he hl hh,← H.add,neg_add_cancel,H.zero,
    ← V.add,neg_add_cancel,V.zero]

theorem hit (t : Boxes e) (u : Corner e) (h : covers t u) (i : Fin n) :
    turn H V t (S.corner u i) = S.corner u (i+2) := by
  have hv := u.2.property
  have hb := limits t.2
  have hh (j : Fin n) : u.2.val < S.high j := hv.2.trans_le (S.tall j)
  have hl (j : Fin n) : -S.low j ≤ u.2.val - t.2.val := by
    linarith [hv.1,S.deep j]
  exact S.slide i (i+2) t ⟨u.1.property.1,h.1⟩
    ⟨by linarith [hl i],hh i⟩ (hl _) (hh _) (hl _) (hh _)
    (by simp [sector,hv.1.not_gt,sub_neg.mpr h.2])

end Slits
end PMix.Sectors
