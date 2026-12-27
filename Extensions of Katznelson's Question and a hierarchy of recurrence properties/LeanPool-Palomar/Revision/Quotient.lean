module
public import Revision.Scheme
public import Revision.Periodic

/-! Continuous quotients on the odometer. Products are ordered from the oldest to the newest factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

namespace Scheme
variable (C : Scheme G)

def stage : ℕ → ℤ → G
  | 0, _ => 1
  | j+1, x => stage j x * (C.B j).pulse x

theorem per (j : ℕ) : Function.Periodic (C.stage j) (C.P.T j) := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro x
    have hu : C.stage j (x+C.P.T (j+1)) = C.stage j x := by
      apply per_eq ih
      simp only [Int.cast_add,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr (C.P.nested (Nat.le_succ j)),add_zero]
    have hv := (C.B j).pulse_per x
    rw [← C.next] at hv
    exact congrArg₂ (· * ·) hu hv

def F (j : ℕ) := C.P.lift j (C.stage j)

theorem Fcont (j : ℕ) : Continuous (C.F j) := C.P.lift_cont _ _

def Q (j : ℕ) (i : ℤ) (x : C.P.Base) := C.F j (C.P.shift i x) * (C.F j x)⁻¹

theorem Qcont (j : ℕ) (i : ℤ) : Continuous (C.Q j i) :=
  ((C.Fcont j).comp (C.P.shift.cont i)).mul (C.Fcont j).inv

theorem Qpoint (j : ℕ) (i t : ℤ) : C.Q j i (C.P.point t) =
    C.stage j (t+i) * (C.stage j t)⁻¹ := by
  simp only [Q,F,Periods.point_shift,C.P.lift_point j (C.per j)]

theorem Qzero (j : ℕ) (x : C.P.Base) : C.Q j 0 x = 1 := by
  rw [Q,C.P.shift.zero,mul_inv_cancel]

theorem Qsum (j : ℕ) (u v : ℤ) (x : C.P.Base) :
    C.Q j (u+v) x = C.Q j u (C.P.shift v x) * C.Q j v x := by
  rw [Q,Q,Q,C.P.shift.add,mul_assoc,inv_mul_cancel_left]

theorem Qstart (i : ℤ) (x : C.P.Base) : C.Q 0 i x = 1 := by
  simp [Q,F,Periods.lift,stage]

end Scheme

end Katznelson.Drive
end
