module
public import Revision.TWindow

/-! Exact evaluation on integer translates of an arbitrary base point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {Y : Type}

theorem read_word {m : ℕ} (hm : 0 < m) {v : ℤ → Y} (hv : Periodic v m)
    (x : Base) (s : ℤ) :
    drum.lift m v (drum.point s + x) = v ((drum.coord m x).val + s) := by
  let a : ℤ := (drum.coord m x).val
  have eq : drum.coord m (drum.point s + x) = drum.coord m (drum.point (a+s)) := by
    change drum.coord m (drum.shift s x) = _
    rw [Periods.move,Periods.coord_point,Int.cast_add,add_comm]
    simp [a]
  rw [Periods.lift,eq]
  exact drum.lift_point m (period hm hv) (a+s)

theorem stay (x : Base) {s j : ℕ} (h : drum.T j ∣ s) :
    drum.coord j (drum.point s + x) = drum.coord j x := by
  change drum.coord j (drum.shift (s:ℤ) x) = _
  rw [Periods.move,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_add]

end Katznelson.Stack
end
