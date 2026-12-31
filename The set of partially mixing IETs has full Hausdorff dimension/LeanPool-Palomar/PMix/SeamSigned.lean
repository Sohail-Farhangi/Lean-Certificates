module

public import PMix.SeamLengths

/-! # The signed interval exchange between the two sides of the slits -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]


abbrev SignedStrip (h g : Fin n → ℝ) :=
  {z : Fin n × ℝ // z.2 ∈ Ico (-h z.1) (g z.1)}

namespace Board
variable (B : Board e n)

def signed (h g : Fin n → ℝ) (he : ∀ i, h i + g i = B.extent i) :
    Strip B.extent ≃ SignedStrip h g where
  toFun p := ⟨(p.val.1,p.val.2 - h p.val.1),
    ⟨by dsimp; linarith [p.property.1],by dsimp; linarith [he p.val.1,p.property.2]⟩⟩
  invFun q := ⟨(q.val.1,h q.val.1+q.val.2),
    ⟨by dsimp; linarith [q.property.1],by dsimp; linarith [he q.val.1,q.property.2]⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (add_sub_cancel_left _ _))

abbrev loR (i : Fin n) := B.low (i+1)
abbrev hiR (i : Fin n) := B.high (i-1)

def west : SignedStrip B.low B.high ≃ SignedStrip B.loR B.hiR where
  toFun p := ⟨(if p.val.2 < 0 then p.val.1-1 else p.val.1+1,p.val.2), by
    simp only [loR,hiR,mem_Ico]
    split
    · rw [sub_add_cancel]
      exact ⟨p.property.1,by linarith [B.high_ge (p.val.1-1-1),B.band.pos]⟩
    rw [add_sub_cancel_right]
    exact ⟨by linarith [B.low_ge (p.val.1+1+1),B.band.pos],p.property.2⟩⟩
  invFun p := ⟨(if p.val.2 < 0 then p.val.1+1 else p.val.1-1,p.val.2), by
    simp only [mem_Ico]
    split
    · exact ⟨p.property.1,by linarith [B.high_ge (p.val.1+1),B.band.pos]⟩
    exact ⟨by linarith [B.low_ge (p.val.1-1),B.band.pos],p.property.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    by_cases h : p.val.2 < 0 <;> simp [h]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    by_cases h : p.val.2 < 0 <;> simp [h]

end Board
end PMix.Sectors
