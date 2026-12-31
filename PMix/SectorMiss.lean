module

public import PMix.SectorSlide

/-! # All other loops close -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Slits
variable (S : Slits H V e n)


theorem miss (t : Boxes e) (z : X)
    (h : ∀ u, covers t u → ∀ i, z ≠ S.corner u i) : turn H V t z = z := by
  rcases S.cover t.1 t.2 z with he|⟨i,x,y,hx,hl,hu,rfl⟩
  · exact he.returning
  have hb := limits t.2
  have hy : y ∈ Ico (-S.low i) (S.high i) := ⟨by linarith,hu⟩
  by_cases hn : y < 0
  · refine S.slide i i t hx hy hl hu ?_ ?_ ?_
    · simpa only [sector,ite_eq_left hn] using hl
    · exact hn.trans_le (le_trans (show (0:ℝ) ≤ e from hb.1.le.trans hb.2) (S.tall _))
    · simp only [sector,ite_eq_left hn,ite_eq_left (show y - t.2.val < 0 by linarith)]
  have he : (t.2.val:ℝ) ≤ y := by
    by_contra! ht
    let u : Corner e :=
      (⟨x,hx.1,hx.2.trans_le (limits t.1).2⟩,⟨y,le_of_not_gt hn,ht.trans_le hb.2⟩)
    exact h u ⟨hx.2,ht⟩ i rfl
  refine S.slide i i t hx hy hl hu ?_ ?_ ?_
  · linarith [S.deep (sector i y)]
  · simpa only [sector,ite_eq_right hn,add_sub_cancel_right] using hu
  simp only [sector,ite_eq_right hn,ite_eq_right (sub_nonneg.mpr he).not_gt]

theorem corners : Corners H V e S.corner := by
  refine ⟨S.pos,S.odd,?_,S.hit,S.miss⟩
  intro u v i j he
  obtain ⟨hx,hy,hj⟩ := S.unique i j _ _ _ _ u.1.property v.1.property u.2.property v.2.property he
  exact ⟨Prod.ext (Subtype.ext hx) (Subtype.ext hy),hj⟩

end Slits
end PMix.Sectors
