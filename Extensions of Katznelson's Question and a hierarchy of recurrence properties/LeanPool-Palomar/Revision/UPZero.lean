module
public import Revision.UPLevel

/-! The identity row change and the corresponding zero displacement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

theorem zero_value {f : ℤ → ℝ} (h : Centered f) : f 0 = 0 := by
  induction h <;> simp_all [rnd]
  norm_num

theorem at_origin (A : Register) (r : A.Row) : A.move 0 r = r := by
  ext i j
  rw [A.move_at,sum_eq_single i]
  · simp [A.diag]
  · intro k _ hk
    have he : A.M 0 k i = 0 := by exact_mod_cast zero_value (A.real k i hk)
    rw [he,mul_zero]
  simp

def diff (s : ℤ) (r : A.Row) := A.move s r-r

theorem chain {d s : ℤ} (h : ∀ r, A.move (d+s) r = A.move s (A.move d r))
    (r v : A.Row) :
    diff (d+s) r = diff d r + diff s (A.move d r-v) + diff s v := by
  unfold diff
  rw [h,map_sub]
  abel

end PET

end RegisterAction

end Katznelson.Lifting
end
