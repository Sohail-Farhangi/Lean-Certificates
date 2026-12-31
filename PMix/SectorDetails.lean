module

public import PMix.SectorCover

/-! # Signed corners from a chart over a reversal -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)


theorem distinguish (i j : Fin n) {x x' y y' : ℝ}
    (hx : x ∈ Ico 0 (e:ℝ)) (hx' : x' ∈ Ico 0 (e:ℝ))
    (hy : y ∈ Ico 0 (e:ℝ)) (hy' : y' ∈ Ico 0 (e:ℝ))
    (hh : B.left C.put i x y = B.left C.put j x' y') :
    x = x' ∧ y = y' ∧ i = j := by
  have ht := congrArg C.read hh
  rw [C.read_left i hx ⟨hy.1,hy.2.trans B.ltD⟩,
    C.read_left j hx' ⟨hy'.1,hy'.2.trans B.ltD⟩,Prod.mk.injEq] at ht
  have he := C.disjoint _ _ _ _ (B.short hx _) (B.short hx' _) ht.1
  have hi : i = j := Fin.castSucc_injective _ he
  subst j
  exact ⟨add_left_cancel ht.1,add_left_cancel ht.2,rfl⟩

def slits : Slits H V e n where
  pos := B.epos
  odd := B.odd
  low := B.low
  high := B.high
  deep i := B.ltD.le.trans (B.low_ge i)
  tall i := B.ltD.le.trans (B.high_ge i)
  left := B.left C.put
  right := B.right C.put
  unique i j _ _ _ _ := C.distinguish i j
  west := C.west
  southL i b _ y hx _ _ := C.left_up i hx y (-b.val)
  southR i b _ y hx _ _ := C.right_up i hx y (-b.val)
  cover := C.covers_all

theorem corners : Corners H V e C.slits.corner := C.slits.corners

end Chart
end PMix.Sectors
