module

public import PMix.SectorInside

/-! # The cover by slits, interiors and the common base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem covers_all (a b : Ioc (0:K) e) (z : X) :
    across H V a.val b.val z ∨
    ∃ i x y, x ∈ Ico 0 (a.val:ℝ) ∧ -B.low i ≤ y - b.val ∧ y < B.high i ∧
      z = B.left C.put i x y := by
  obtain ⟨i,x,y,hx,hy,rfl⟩ := C.full z
  have hb := Slits.limits b
  have ha := Slits.limits a
  by_cases h : (b.val:ℝ) ≤ y
  · rcases le_or_gt (a.val:ℝ) x with h'|h'
    · exact .inl (C.in_tile a b hx hy h' h)
    right
    cases i using Fin.lastCases with
    | last =>
      refine ⟨0,x,y - B.r (Fin.last n),⟨hx.1,h'⟩,?_,?_,?_⟩
      · rw [Board.low,lower_zero,Fin.val_last,← B.last]
        linarith
      · linarith [hy.2,B.high_ge 0,B.band.pos]
      rw [C.zero ⟨hx.1,h'.trans_le ha.2⟩,add_sub_cancel]
    | cast i =>
      refine ⟨i,x,y-B.a i.val,⟨hx.1,h'⟩,?_,?_,?_⟩
      · by_cases hi : i = 0
        · subst i
          rw [Fin.val_zero,B.vert.zero]
          linarith [B.low_ge 0,B.band.pos]
        rw [Board.low,lower_pos hi,Fin.val_castSucc]
        linarith
      · linarith [hy.2,B.roof i]
      rw [Board.left,add_sub_cancel]
  rcases le_or_gt (a.val:ℝ) (B.L i + x) with h'|h'
  · exact .inl (C.in_base a b (B.inside hx) h' ⟨hy.1,lt_of_not_ge h⟩)
  have hi : i = 0 := by_contra (fun hn ↦ h'.not_ge (away a hn hx.1))
  subst i
  rw [B.start,zero_add] at h'
  right
  exact ⟨0,x,y,⟨hx.1,h'⟩,by linarith [B.low_ge 0,B.ltD,hy.1],
    by linarith [B.high_ge 0,B.ltD],by rw [Board.left,Fin.val_zero,Fin.castSucc_zero,
      B.vert.zero,zero_add]⟩

end Chart
end PMix.Sectors
