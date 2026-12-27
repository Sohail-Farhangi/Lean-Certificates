module
public import Revision.XKZGuard

/-! The digit does not move at the safe points under errors of size
less than one unit of the coarser scale. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {x y B w : ℤ} {L : ℕ}

def digit (B w : ℤ) (j : Fin L) (x : ℤ) : ZMod 2 :=
  ((x / w + 2 * (j.val:ℤ)) / B : ℤ)

theorem near (hw : 0 < w) (hy : |y| < w) :
    x / w - 1 ≤ (x+y) / w ∧ (x+y) / w ≤ x / w + 1 := by
  have h₁ := (Int.le_ediv_iff_mul_le hw).mp (le_refl (x / w))
  have h₂ := (Int.ediv_lt_iff_lt_mul hw).mp (show x / w < x / w + 1 by omega)
  constructor
  · rw [Int.le_ediv_iff_mul_le hw]
    linarith [(abs_lt.mp hy).1]
  · have : (x+y) / w < x / w + 2 := by
      rw [Int.ediv_lt_iff_lt_mul hw]
      linarith [(abs_lt.mp hy).2]
    omega

theorem still (hw : 0 < w) (hB : 0 < B) {j : Fin L}
    (hs : ¬ unsafeAt B (x / w) j) (hy : |y| < w) :
    digit B w j (x+y) = digit B w j x := by
  let r := x / w + 2 * (j.val:ℤ) + 1
  have a : 2 ≤ r % B := not_lt.mp hs
  have b := Int.emod_lt_of_pos r hB
  have c := Int.emod_add_mul_ediv r B
  have e (t : ℤ) (ht : r - 2 ≤ t ∧ t ≤ r) : t / B = r / B := by
    have h := (Int.ediv_emod_unique (a:=t) (q:=r/B) (r:=t - B * (r / B)) hB).mpr
      ⟨by ring,by omega,by omega⟩
    exact h.1
  have hd := near (x:=x) hw hy
  unfold digit
  rw [e ((x+y)/w+2*(j.val:ℤ)) (by unfold r; omega), e (x/w+2*(j.val:ℤ)) (by unfold r; omega)]


theorem move (hw : 0 < w) (hB : 0 < B) (j : Fin L) (x a : ℤ) :
    digit B w j (x+a*(B*w)) = digit B w j x + (a:ZMod 2) := by
  unfold digit
  rw [← mul_assoc, Int.add_mul_ediv_right _ _ hw.ne', add_right_comm,
    Int.add_mul_ediv_right _ _ hB.ne', Int.cast_add]

theorem fixed (hw : 0 < w) (hB : 0 < B) (j : Fin L) (x : ℤ) (e : 2*B*w ∣ y) :
    digit B w j (x+y) = digit B w j x := by
  obtain ⟨k,rfl⟩ := e
  rw [show 2*B*w*k = (2*k)*(B*w) by ring, move hw hB]
  push_cast
  have h : (2:ZMod 2) = 0 := by decide
  simp [h]

end Katznelson.Correspondence.Kriz
end
